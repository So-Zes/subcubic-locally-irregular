import SubcubicLocallyIrregular.Palette.BridgeShifts
import SubcubicLocallyIrregular.Palette.LocalPalette

/-!
# Gluing star palettes

Local labels preserve the old colour classes within each star. If they agree across the
nonbridges, translating across bridge cuts produces a separating edge-colouring. See Section 4
of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A local relabelling preserving star partitions can be glued across bridges. -/
theorem separableWith_three_of_bridge_palette {n k : ℕ} {G : SimpleGraph (Fin n)}
    {c : Sym2 (Fin n) → Fin k} (hc : Separates G c) {g : Fin n → Fin n → ZMod 3}
    (hstar : StarEquivalent G c g)
    (hagrees : ∀ u v, G.Adj u v → ¬G.IsBridge s(u, v) → g u v = g v u) :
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
      colorDeg G b (b s(u, v)) u = colorDeg G c (c s(u, v)) u := by
    unfold colorDeg
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro huw
    change (b s(u, w) = b s(u, v)) ↔ c s(u, w) = c s(u, v)
    rw [hedge u w huw, hedge u v huv, add_left_inj]
    exact hstar u w v huw huv
  refine ⟨b, fun u v huv h => hc u v huv ?_⟩
  have hv := count v u huv.symm
  rw [Sym2.eq_swap (a := v) (b := u)] at hv
  exact (count u v huv).symm.trans (h.trans hv)

end SubcubicLocallyIrregular
