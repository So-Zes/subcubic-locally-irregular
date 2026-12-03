import SubcubicLocallyIrregular.FinStatement

/-!
# Translating local palettes across bridges

A bridge cuts the graph into shores. Adding the corresponding difference of labels on one shore
changes only the discrepancy across that bridge. Sum these translations to match every pair of
opposite incidences. See Section 4 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- Translating each vertex palette can reconcile labels across every bridge. -/
theorem exists_bridge_shifts {n : ℕ} {G : SimpleGraph (Fin n)}
    (g : Fin n → Fin n → ZMod 3)
    (hagrees : ∀ u v, G.Adj u v → ¬G.IsBridge s(u, v) → g u v = g v u) :
    ∃ x : Fin n → ZMod 3, ∀ u v, G.Adj u v → g u v + x u = g v u + x v := by
  classical
  have cut (e : Sym2 (Fin n)) : ∃ f : Fin n → ZMod 3, ∀ u v, G.Adj u v →
      f u - f v = if e = s(u, v) then g v u - g u v else 0 := by
    by_cases hbridge : G.IsBridge e
    · revert hbridge
      refine Sym2.inductionOn e ?_
      intro a b hbridge
      let K := G.deleteEdges {s(a, b)}
      have hab : ¬ K.Reachable a b := SimpleGraph.isBridge_iff.mp hbridge
      refine ⟨fun z => if K.Reachable a z then g b a - g a b else 0, fun u v huv => ?_⟩
      by_cases he : s(a, b) = s(u, v)
      · rw [ite_eq_left he]
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab]
      · rw [ite_eq_right he]
        have hK : K.Adj u v :=
          SimpleGraph.deleteEdges_adj.mpr ⟨huv, fun h => he (Set.mem_singleton_iff.mp h).symm⟩
        have hreach : K.Reachable a u ↔ K.Reachable a v :=
          ⟨fun h => h.trans hK.reachable, fun h => h.trans hK.symm.reachable⟩
        simp only [hreach, sub_self]
    · refine ⟨fun _ => 0, fun u v huv => ?_⟩
      by_cases he : e = s(u, v)
      · subst e
        simp [hagrees u v huv hbridge]
      · simp [he]
  choose f hf using cut
  let x (v : Fin n) := ∑ e, f e v
  refine ⟨x, fun u v huv => ?_⟩
  have hdiff : x u - x v = g v u - g u v := by
    dsimp only [x]
    rw [← Finset.sum_sub_distrib]
    simp [hf _ u v huv]
  linear_combination hdiff

end SubcubicLocallyIrregular
