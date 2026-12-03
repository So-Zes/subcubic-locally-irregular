import SubcubicLocallyIrregular.Palette.BridgePalette
import SubcubicLocallyIrregular.Palette.ExtendStarPalette
import SubcubicLocallyIrregular.Palette.DegreeTwoEdgePalette

/-!
# Colouring when the nonbridge core has degree at most two

Compress the palette on the nonbridges, extend it to each star, and translate across bridge
cuts. This handles the case with no selected cubic centre. See Section 4 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- If every nonbridge component has maximum degree two, compress its edge
palette and extend it to the original stars. -/
theorem separableWith_three_of_simple_bridge_core {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ u, deg G u ≤ 3) (hfour : SeparableWith G 4)
    (hcore : ∀ u, deg (G.deleteEdges {e | G.IsBridge e}) u ≤ 2) :
    SeparableWith G 3 := by
  classical
  let K := G.deleteEdges {e | G.IsBridge e}
  obtain ⟨c, hc⟩ := hfour
  obtain ⟨d, hd⟩ := exists_degree_two_edge_palette hcore c
  have hKG : K ≤ G := fun _ _ h => (SimpleGraph.deleteEdges_adj.mp h).1
  obtain ⟨g, hg, hagree⟩ := exists_extended_star_palette hKG hdeg hd
  apply separableWith_three_of_bridge_palette hc hg
  intro u v huv hn
  have hK : K.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, hn⟩
  rw [hagree u v hK, hagree v u hK.symm, Sym2.eq_swap (a := v) (b := u)]

end SubcubicLocallyIrregular
