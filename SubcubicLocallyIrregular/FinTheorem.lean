import SubcubicLocallyIrregular.Reduction.ConnectedReduction
import SubcubicLocallyIrregular.Palette.CubicShore
import SubcubicLocallyIrregular.Palette.SimpleBridgeCore
import SubcubicLocallyIrregular.Reconstruction.CactusReconstruction

/-!
# A three-colouring on finitely numbered vertices

Reduce to a connected graph with four colours, apply the cubic-shore colouring or decompose at
independent cubic centres, and assemble the three-colouring in each case. See Section 7 of the
paper.
-/

namespace SubcubicLocallyIrregular

/-- Every decomposable graph on finitely many numbered vertices with degrees at most three has a
separating three-colouring. -/
theorem targetProp : TargetProp := by
  apply target_of_connected_reduction
  intro n G hdeg hfour hconn
  classical
  by_cases hshore : ∃ side : Fin n → Bool,
      (∀ u v, G.Adj u v → side u ≠ side v) ∧ (∀ u, side u = true → deg G u = 3)
  · obtain ⟨side, hcross, hcubic⟩ := hshore
    exact separableWith_three_of_cubic_shore side hdeg hcross hcubic
  have count (F : SimpleGraph (Fin n)) (u : Fin n) : (F.neighborSet u).ncard = deg F u := by
    have hs : (↑(Finset.univ.filter (F.Adj u)) : Set (Fin n)) = F.neighborSet u := by
      ext w
      simp
    exact (congrArg Set.ncard hs.symm).trans (Set.ncard_coe_finset _)
  obtain hcore | ⟨I, hI, hc⟩ := exists_cactus_complement hconn
    (fun u => (count G u).trans_le (hdeg u))
  · exact separableWith_three_of_simple_bridge_core hdeg hfour
      (fun u => (count _ u).symm.trans_le (hcore u))
  · exact separableWith_three_of_cactus_centres hdeg hI hc Ports.cycle_tables
      Ports.theta_tables Ports.pendant_cycle_tables

end SubcubicLocallyIrregular
