import SubcubicLocallyIrregular.Ports.MarkedJunction
import SubcubicLocallyIrregular.Reconstruction.PureCycleCentres
import SubcubicLocallyIrregular.Reconstruction.RootedCactus
import SubcubicLocallyIrregular.Reconstruction.ReadBranchRows

/-!
# Colouring a nonempty system of cubic centres

Apply the cycle, rooted-tree or two-mark construction according to the shape of the complement.
These cases supply the final connected-graph colouring. See Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- Assign the red stars and realize the compatible port states in the
cactus, restoring one cubic centre for the three-arm case. -/
theorem separableWith_three_of_cactus_centres {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ u, deg G u ≤ 3) {I : Set (Fin n)} (hI : I.Nonempty)
    (hc : CactusComplement G I) (hcycle : Ports.CycleLaw)
    (htheta : Ports.ThetaLaw) (hpend : Ports.PendantLaw) : SeparableWith G 3 := by
  classical
  obtain h | ⟨b, h⟩ | h := cactus_cases hc
  · exact separableWith_of_cycle_complement hdeg hI hc h hpend
  · exact separableWith_of_good_cycle hdeg hc h hcycle
  · obtain ⟨w, hw⟩ := hI
    obtain ⟨layout⟩ := exists_centre_layout hdeg hc h hw
    obtain ⟨a, p, ha, hp, he⟩ := Ports.two_mark_star layout.regular layout.marked
      layout.left_root layout.right_root htheta
    exact separableWith_of_centre_layout hc hw layout a p ha hp he

end SubcubicLocallyIrregular
