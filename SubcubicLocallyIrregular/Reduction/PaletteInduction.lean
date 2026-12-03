import SubcubicLocallyIrregular.FinStatement

/-!
# Reduction to four colours

Set aside the last colour class and reduce the remainder to three colours by induction. Restoring
the omitted class in a fresh fourth colour gives the input to the four-to-three implication.
See Section 3 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- It suffices to reduce separating four-colourings of subcubic graphs. -/
theorem target_of_four_to_three
    (reduce : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, deg G v ≤ 3) →
      SeparableWith G 4 → SeparableWith G 3) : TargetProp := by
  classical
  intro n
  have counts {k l : ℕ} {A B : SimpleGraph (Fin n)}
      {a : Sym2 (Fin n) → Fin k} {b : Sym2 (Fin n) → Fin l} {i : Fin k} {j : Fin l}
      (h : ∀ u v, (A.Adj u v ∧ a s(u, v) = i) ↔ (B.Adj u v ∧ b s(u, v) = j))
      (v : Fin n) : colorDeg A a i v = colorDeg B b j v := by
    unfold colorDeg
    apply congrArg Finset.card
    ext w
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h v w
  have solve (k : ℕ) : ∀ G : SimpleGraph (Fin n), (∀ v, deg G v ≤ 3) →
      SeparableWith G k → SeparableWith G 3 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro G hd ⟨c, hc⟩
      by_cases hs : k ≤ 3
      · let f (i : Fin k) := i.castLE hs
        have hdeg (i : Fin k) (v : Fin n) :
            colorDeg G (fun e => f (c e)) (f i) v = colorDeg G c i v := by
          apply counts
          intro u w
          exact and_congr_right fun _ => Fin.castLE_inj (hmn := hs)
        refine ⟨fun e => f (c e), fun u v h => ?_⟩
        simpa only [hdeg] using hc u v h
      let m := k - 1
      have hm : m < k := by dsimp [m]; omega
      have hmpos : 0 < m := by dsimp [m]; omega
      let last : Fin k := ⟨m, hm⟩
      let down (i : Fin k) : Fin m := if h : i.val < m then ⟨i.val, h⟩ else ⟨0, hmpos⟩
      have hval {i : Fin k} (hi : i ≠ last) : (down i).val = i.val := by
        have hne : i.val ≠ m := fun h => hi (Fin.ext h)
        have hil := i.isLt
        have hlt : i.val < m := by dsimp only [m] at hne ⊢; omega
        simp [down, hlt]
      let H := G.deleteEdges {e | c e = last}
      have adj (u v) : H.Adj u v ↔ G.Adj u v ∧ c s(u, v) ≠ last :=
        SimpleGraph.deleteEdges_adj
      have hdegH (u) : deg H u ≤ 3 := by
        apply le_trans _ (hd u)
        unfold deg
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact ((adj u w).mp hw).1
      have hlow (i : Fin k) (hi : i ≠ last) (v : Fin n) :
          colorDeg H (fun e => down (c e)) (down i) v = colorDeg G c i v := by
        apply counts
        intro u w
        constructor
        · rintro ⟨hu, he⟩
          obtain ⟨hg, hne⟩ := (adj u w).mp hu
          exact ⟨hg, Fin.ext (by simpa only [hval hne, hval hi] using congrArg Fin.val he)⟩
        · rintro ⟨hg, he⟩
          exact ⟨(adj u w).mpr ⟨hg, fun h => hi (he.symm.trans h)⟩, congrArg down he⟩
      obtain ⟨d, hdsep⟩ := ih m hm H hdegH ⟨fun e => down (c e), by
        intro u v hu
        obtain ⟨hg, hne⟩ := (adj u v).mp hu
        simpa only [hlow _ hne] using hc u v hg⟩
      -- The omitted class retains its original incident counts in the fresh fourth colour.
      let b (e : Sym2 (Fin n)) : Fin 4 := if c e = last then Fin.last 3 else (d e).castSucc
      have hnew (v : Fin n) : colorDeg G b (Fin.last 3) v = colorDeg G c last v := by
        apply counts
        intro u w
        apply and_congr_right
        intro _
        by_cases he : c s(u, w) = last
        · simp [b, he]
        · rw [show b s(u, w) = (d s(u, w)).castSucc from ite_eq_right he]
          exact iff_of_false (Fin.castSucc_ne_last _) he
      have hold (i : Fin 3) (v : Fin n) : colorDeg G b i.castSucc v = colorDeg H d i v := by
        apply counts
        intro u w
        by_cases he : c s(u, w) = last
        · rw [show b s(u, w) = Fin.last 3 from ite_eq_left he]
          exact iff_of_false (fun h => (Fin.castSucc_ne_last i).symm h.2)
            (fun h => ((adj u w).mp h.1).2 he)
        · simp [b, he, adj]
      apply reduce n G hd
      refine ⟨b, fun u v hg => ?_⟩
      by_cases he : c s(u, v) = last
      · rw [show b s(u, v) = Fin.last 3 from ite_eq_left he, hnew, hnew]
        simpa only [he] using hc u v hg
      · rw [show b s(u, v) = (d s(u, v)).castSucc from ite_eq_right he, hold, hold]
        exact hdsep u v ((adj u v).mpr ⟨hg, he⟩)
  intro G hd ⟨k, hsep⟩
  exact solve k G hd hsep

end SubcubicLocallyIrregular
