import SubcubicLocallyIrregular.FinTheorem
import SubcubicLocallyIrregular.Transport

/-!
# Three colours for decomposable subcubic graphs

The finite-vertex theorem of Section 7 and the transport in Section 8 of the paper give
the result in terms of the degrees of the colour classes of an edge-colouring.
-/

namespace SubcubicLocallyIrregular

open Classical

/-- Every decomposable finite simple graph of maximum degree at most three has a locally
irregular edge-colouring with at most three colours. -/
theorem exists_three_coloring {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg : G.maxDegree ≤ 3) (hG : IsDecomposable G) :
    ∃ c : G.edgeSet → Fin 3, IsLocallyIrregularEdgeColoring G c :=
  exists_three_coloring_of_targetProp targetProp G hdeg hG

end SubcubicLocallyIrregular
