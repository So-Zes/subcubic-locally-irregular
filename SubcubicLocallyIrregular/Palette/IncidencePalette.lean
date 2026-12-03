import SubcubicLocallyIrregular.Palette.BridgeShifts

/-!
# From incidence counts to edge colours

Match directed labels across bridges by translations. These preserve the local counts compared
by a separating colouring and yield one symmetric label on every edge. See Section 5 of the
paper.
-/

namespace SubcubicLocallyIrregular

open Classical in
/-- The multiplicity of the label on the incidence from `u` towards `v` at `u`. -/
noncomputable def incidenceColourDeg {n : ℕ} (G : SimpleGraph (Fin n))
    (g : Fin n → Fin n → ZMod 3) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => G.Adj u w ∧ g u w = g u v).card

/-- Directed labels separating all edges can be glued when they agree on nonbridges. -/
theorem separableWith_three_of_incidence_palette {n : ℕ} {G : SimpleGraph (Fin n)}
    {g : Fin n → Fin n → ZMod 3}
    (hagrees : ∀ u v, G.Adj u v → ¬G.IsBridge s(u, v) → g u v = g v u)
    (hsep : ∀ u v, G.Adj u v → incidenceColourDeg G g u v ≠ incidenceColourDeg G g v u) :
    SeparableWith G 3 := by
  classical
  obtain ⟨x, hx⟩ := exists_bridge_shifts g hagrees
  let f (u v : Fin n) := if G.Adj u v then g u v + x u else 0
  have hsymm (u v : Fin n) : f u v = f v u := by
    by_cases h : G.Adj u v
    · simpa [f, h, h.symm] using hx u v h
    · simp [f, h, show ¬G.Adj v u from fun h' => h h'.symm]
  let b : Sym2 (Fin n) → ZMod 3 := Sym2.lift ⟨f, hsymm⟩
  have hedge (u v : Fin n) (h : G.Adj u v) : b s(u, v) = g u v + x u := by
    simp [b, f, h, Sym2.lift_mk]
  have count (u v : Fin n) (huv : G.Adj u v) :
      colorDeg G b (b s(u, v)) u = incidenceColourDeg G g u v := by
    unfold colorDeg incidenceColourDeg
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro huw
    change (b s(u, w) = b s(u, v)) ↔ g u w = g u v
    rw [hedge u w huw, hedge u v huv, add_left_inj]
  refine ⟨b, fun u v huv h => hsep u v huv ?_⟩
  have hv := count v u huv.symm
  rw [Sym2.eq_swap (a := v) (b := u)] at hv
  exact (count u v huv).symm.trans (h.trans hv)

end SubcubicLocallyIrregular
