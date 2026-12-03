import Mathlib

/-!
# Preserving comparisons in a graph of degree at most two

Remove a vertex and, when it has two neighbours, join them to retain their comparison. A third
label suffices to restore the deleted vertex. See Section 3 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A degree-two graph permits three vertex labels preserving every edge comparison. -/
theorem exists_degree_two_labels {V α : Type*} [Finite V] (D : SimpleGraph V)
    (hd : ∀ u, (D.neighborSet u).ncard ≤ 2) (p : V → α) :
    ∃ q : V → ZMod 3, ∀ u v, D.Adj u v → (q u = q v ↔ p u = p v) := by
  classical
  let _ := Fintype.ofFinite V
  let Two (G : SimpleGraph V) : Prop := ∀ u a b c, G.Adj u a → G.Adj u b → G.Adj u c →
    a = b ∨ a = c ∨ b = c
  have solve (s : Finset V) (G : SimpleGraph V) (hG : Two G) :
      ∃ q : V → ZMod 3, ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → (q u = q v ↔ p u = p v) := by
    induction s using Finset.induction_on generalizing G with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert z s hz ih =>
      -- Removing z and joining its neighbours keeps their mutual comparison.
      let E : SimpleGraph V := {
        Adj u v := u ≠ z ∧ v ≠ z ∧ u ≠ v ∧ (G.Adj u v ∨ G.Adj z u ∧ G.Adj z v)
        symm := ⟨by
          rintro u v ⟨hu, hv, huv, h | ⟨hzu, hzv⟩⟩
          · exact ⟨hv, hu, huv.symm, Or.inl h.symm⟩
          · exact ⟨hv, hu, huv.symm, Or.inr ⟨hzv, hzu⟩⟩⟩
        loopless := ⟨fun _ h => h.2.2.1 rfl⟩ }
      have twoE : Two E := by
        intro u a b c ha hb hc
        change _ ∧ _ ∧ _ ∧ (_ ∨ _ ∧ _) at ha hb hc
        by_cases hzu : G.Adj z u
        · have huz := hzu.symm
          -- At most one old neighbour of u survives and at most one is added from z.
          have old (i j) := hG u i j z
          have new (i j) := hG z i j u
          grind only
        · exact hG u a b c (ha.2.2.2.resolve_right fun h => hzu h.1)
            (hb.2.2.2.resolve_right fun h => hzu h.1)
            (hc.2.2.2.resolve_right fun h => hzu h.1)
      obtain ⟨q, hq⟩ := ih E twoE
      let N := s.filter (G.Adj z)
      have away {u : V} (hu : u ∈ s) : u ≠ z := fun h => hz (h ▸ hu)
      have pair {u v : V} (hu : u ∈ N) (hv : v ∈ N) : q u = q v ↔ p u = p v := by
        rcases Finset.mem_filter.mp hu with ⟨hus, hzu⟩
        rcases Finset.mem_filter.mp hv with ⟨hvs, hzv⟩
        by_cases huv : u = v
        · simp [huv]
        · exact hq u hus v hvs ⟨away hus, away hvs, huv, Or.inr ⟨hzu, hzv⟩⟩
      obtain ⟨t, ht⟩ : ∃ t : ZMod 3, ∀ w ∈ N, (t = q w ↔ p z = p w) := by
        by_cases h : ∃ w ∈ N, p z = p w
        · obtain ⟨v, hv, hp⟩ := h
          exact ⟨q v, fun w hw => hp ▸ pair hv hw⟩
        · have bound : N.card ≤ 2 := by
            by_contra! hlarge
            obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlarge
            have heq := hG z a b c (Finset.mem_filter.mp ha).2
              (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
            tauto
          have missing : ∃ t : ZMod 3, t ∉ N.image q := by
            by_contra! hall
            have hn := (Finset.card_image_le (s := N) (f := q)).trans bound
            rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, ZMod.card] at hn
            omega
          obtain ⟨t, ht⟩ := missing
          exact ⟨t, fun w hw => iff_of_false
            (fun he => ht (he ▸ Finset.mem_image_of_mem q hw)) (fun he => h ⟨w, hw, he⟩)⟩
      refine ⟨Function.update q z t, fun u hu v hv huv => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · rw [Function.update_self, Function.update_of_ne huv.ne.symm]
        exact ht v (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_insert_of_ne hv huv.ne.symm, huv⟩)
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · rw [Function.update_self, Function.update_of_ne huv.ne]
        exact eq_comm.trans ((ht u (Finset.mem_filter.mpr ⟨hus, huv.symm⟩)).trans eq_comm)
      · rw [Function.update_of_ne (away hus), Function.update_of_ne (away hvs)]
        exact hq u hus v hvs ⟨away hus, away hvs, huv.ne, Or.inl huv⟩
  have hD : Two D := by
    intro u a b c ha hb hc
    by_contra! h
    exact (hd u).not_gt <| (Set.two_lt_ncard_iff (D.neighborSet u).toFinite).mpr
      ⟨a, b, c, ha, hb, hc, h⟩
  obtain ⟨q, hq⟩ := solve Finset.univ D hD
  exact ⟨q, fun u v => hq u (Finset.mem_univ _) v (Finset.mem_univ _)⟩

end SubcubicLocallyIrregular
