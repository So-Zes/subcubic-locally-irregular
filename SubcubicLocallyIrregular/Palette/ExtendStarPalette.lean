import SubcubicLocallyIrregular.Palette.LocalPalette

/-!
# Extending a partial star palette

A permutation of three labels at each vertex agrees with the given partial palette and extends
it to all original incident edges. See Section 4 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A consistent partial palette at a star extends to all incident edges. -/
theorem exists_extended_star_palette {n k : ℕ} {G H : SimpleGraph (Fin n)} (hHG : H ≤ G)
    (hdeg : ∀ u, deg G u ≤ 3) {c : Sym2 (Fin n) → Fin k} {d : Sym2 (Fin n) → ZMod 3}
    (hd : StarEquivalent H c (fun u v => d s(u, v))) :
    ∃ g, StarEquivalent G c g ∧ ∀ u v, H.Adj u v → g u v = d s(u, v) := by
  classical
  obtain ⟨base, hbase⟩ := exists_local_trits hdeg c
  have align (u : Fin n) : ∃ σ : Equiv.Perm (ZMod 3),
      ∀ v, H.Adj u v → σ (base u v) = d s(u, v) := by
    have same (v w : Fin n) (hv : H.Adj u v) (hw : H.Adj u w) :
        base u v = base u w ↔ d s(u, v) = d s(u, w) :=
      (hbase u v w (hHG hv) (hHG hw)).trans (hd u v w hv hw).symm
    let Used := {i : ZMod 3 // ∃ v, H.Adj u v ∧ base u v = i}
    have represented (i : Used) : ∃ v, H.Adj u v ∧ base u v = i.val := i.property
    choose rep hadj hlabel using represented
    let prescribed (i : Used) := d s(u, rep i)
    have hinj : Function.Injective prescribed := by
      intro i j h
      apply Subtype.ext
      exact (hlabel i).symm.trans (((same _ _ (hadj i) (hadj j)).mpr h).trans (hlabel j))
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : Used => i.val)
      prescribed Subtype.val_injective hinj
    refine ⟨σ, ?_⟩
    intro v hv
    let i : Used := ⟨base u v, v, hv, rfl⟩
    exact (hσ i).trans ((same _ _ (hadj i) hv).mp (hlabel i))
  choose σ hσ using align
  refine ⟨fun u v => σ u (base u v), ?_, hσ⟩
  intro u v w hv hw
  exact (σ u).injective.eq_iff.trans (hbase u v w hv hw)

end SubcubicLocallyIrregular
