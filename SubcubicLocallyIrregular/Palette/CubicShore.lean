import SubcubicLocallyIrregular.Palette.DegreeTwoEdgePalette
import SubcubicLocallyIrregular.Palette.ThinShore

/-!
# Colouring graphs with a cubic shore

Give every star on the cubic shore one colour. Two retained edges at each cubic vertex of the
other shore receive different colours, so its colour-degrees are at most two. See Section 3 of
the paper.
-/

namespace SubcubicLocallyIrregular

/-- One cubic shore gives a separating three-colouring by uniformly colouring its stars. -/
theorem separableWith_three_of_cubic_shore {n : ℕ} {G : SimpleGraph (Fin n)}
    (side : Fin n → Bool) (hdeg : ∀ v, deg G v ≤ 3)
    (hcross : ∀ u v, G.Adj u v → side u ≠ side v)
    (hcubic : ∀ u, side u = true → deg G u = 3) : SeparableWith G 3 := by
  classical
  obtain ⟨K, hKG, hthin, hretain⟩ := exists_thin_shore side hdeg hcross
  have opposite (u v : Fin n) (huv : G.Adj u v) (hu : side u = true) :
      side v = false := by
    cases hv : side v with
    | false => rfl
    | true => exact False.elim (hcross u v huv (hu.trans hv.symm))
  have other (u v : Fin n) (huv : G.Adj u v) (hu : side u = false) :
      side v = true := by
    cases hv : side v with
    | false => exact False.elim (hcross u v huv (hu.trans hv.symm))
    | true => rfl
  let tagPair (u v : Fin n) : Fin (n + 1) :=
    if side u = true ∧ side v = false then u.castSucc
    else if side v = true ∧ side u = false then v.castSucc else 0
  have hsym (u v : Fin n) : tagPair u v = tagPair v u := by
    cases hu : side u <;> cases hv : side v <;> simp [tagPair, hu, hv]
  let tag : Sym2 (Fin n) → Fin (n + 1) := Sym2.lift ⟨tagPair, hsym⟩
  have tag_of_true (u v : Fin n) (hu : side u = true) (huv : G.Adj u v) :
      tag s(u, v) = u.castSucc := by
    simp [tag, Sym2.lift_mk, tagPair, hu, opposite u v huv hu]
  obtain ⟨d, hd⟩ := exists_degree_two_edge_palette hthin tag
  have localColour (u : Fin n) : ∃ t : Fin 3, ∀ v, side u = true → K.Adj u v →
      t = d s(u, v) := by
    by_cases h : ∃ z, K.Adj u z
    · obtain ⟨z, hz⟩ := h
      refine ⟨d s(u, z), fun v hu hv => (hd u z v hz hv).2 ?_⟩
      rw [tag_of_true u z hu (hKG hz), tag_of_true u v hu (hKG hv)]
    · exact ⟨0, fun v _ hv => (h ⟨v, hv⟩).elim⟩
  choose q q_eq using localColour
  let b (e : Sym2 (Fin n)) : Fin 3 := Fin.lastCases 0 q (tag e)
  have colour_of_true (u v : Fin n) (hu : side u = true) (huv : G.Adj u v) :
      b s(u, v) = q u := by simp [b, tag_of_true u v hu huv]
  have high (u : Fin n) (hu : side u = true) : colorDeg G b (q u) u = 3 := by
    refine Eq.trans ?_ (hcubic u hu)
    unfold colorDeg deg
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun h => ⟨h, colour_of_true u v hu h⟩⟩
  have low (u : Fin n) (hu : side u = false) (i : Fin 3) : colorDeg G b i u < 3 := by
    by_contra! h
    let N := Finset.univ.filter (G.Adj u)
    let S := Finset.univ.filter fun v => G.Adj u v ∧ b s(u, v) = i
    have hsub : S ⊆ N := Finset.monotone_filter_right _ fun _ _ hw => hw.1
    change 3 ≤ S.card at h
    have hdeg' : deg G u = 3 := le_antisymm (hdeg u) (h.trans (Finset.card_le_card hsub))
    have hall : S = N := Finset.eq_of_subset_of_card_le hsub ((hdeg u).trans h)
    have same (v : Fin n) (hv : G.Adj u v) : b s(u, v) = i := by
      have hN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      exact (Finset.mem_filter.mp (hall ▸ hN : v ∈ S)).2.2
    have two : 1 < (Finset.univ.filter (K.Adj u)).card := by
      change 1 < deg K u
      rw [hretain u hu hdeg']
      decide
    obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp two
    have huv := (Finset.mem_filter.mp hv).2
    have huw := (Finset.mem_filter.mp hw).2
    have agree (z : Fin n) (hz : K.Adj u z) : d s(u, z) = i := by
      have ht := other u z (hKG hz) hu
      rw [Sym2.eq_swap (a := u) (b := z), ← q_eq z u ht hz.symm,
        ← colour_of_true z u ht (hKG hz.symm), Sym2.eq_swap (a := z) (b := u)]
      exact same z (hKG hz)
    have ht := (hd u v w huv huw).1 ((agree v huv).trans (agree w huw).symm)
    rw [Sym2.eq_swap (a := u) (b := v), Sym2.eq_swap (a := u) (b := w),
      tag_of_true v u (other u v (hKG huv) hu) (hKG huv.symm),
      tag_of_true w u (other u w (hKG huw) hu) (hKG huw.symm)] at ht
    exact hvw (Fin.castSucc_injective _ ht)
  refine ⟨b, fun u v huv => ?_⟩
  cases hu : side u with
  | false =>
    have hv := other u v huv hu
    have hcol : b s(u, v) = q v := by
      rw [Sym2.eq_swap (a := u) (b := v), colour_of_true v u hv huv.symm]
    rw [hcol, high v hv]
    exact (low u hu _).ne
  | true =>
    rw [colour_of_true u v hu huv, high u hu]
    exact (low v (opposite u v huv hu) _).ne'

end SubcubicLocallyIrregular
