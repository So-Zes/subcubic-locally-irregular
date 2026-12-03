import SubcubicLocallyIrregular.Palette.IncidencePalette
import SubcubicLocallyIrregular.Reconstruction.StarRows

/-!
# Reading a colouring from compatible rows

Convert the hues in the vertex rows to incidence labels. Links on the edges give matching hues
and different colour-degrees, which produce a separating three-colouring. See Section 5 of the
paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- Matching the two port states of every edge realizes a separating global colouring. -/
theorem separableWith_of_star_rows {n : ℕ} {G : SimpleGraph (Fin n)}
    (r : ∀ u, StarRow G u)
    (h : ∀ u v, G.Adj u v → link ((r u).get v) ((r v).get u)) :
    SeparableWith G 3 := by
  classical
  let g (u v : Fin n) : ZMod 3 := ((r u).get v).hue
  have count (u v : Fin n) (huv : G.Adj u v) :
      incidenceColourDeg G g u v = ((r u).get v).extra.val + 1 := by
    rw [(r u).count v huv]
    let s := Finset.univ.filter fun w => G.Adj u w ∧ g u w = g u v
    have hs : (↑s : Set (Fin n)) =
        {w | G.Adj u w ∧ ((r u).get w).hue = ((r u).get v).hue} := by
      ext w
      simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      rfl
    exact (Set.ncard_coe_finset s).symm.trans (congrArg Set.ncard hs)
  apply separableWith_three_of_incidence_palette (g := g)
  · exact fun u v huv _ => (h u v huv).1
  · intro u v huv heq
    rw [count u v huv, count v u huv.symm] at heq
    exact (h u v huv).2 (Fin.ext (Nat.add_right_cancel heq))

end SubcubicLocallyIrregular.Ports
