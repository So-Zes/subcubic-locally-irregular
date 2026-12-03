import SubcubicLocallyIrregular.FinStatement

/-!
# Three labels at a subcubic star

At most three colours occur at any vertex. Inject its used colours into the three residues to
preserve all equalities between colours at that vertex. See Section 4 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- The local labels induce the same partition of each star as the original colouring. -/
def StarEquivalent {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin k)
    (g : Fin n → Fin n → ZMod 3) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → (g u v = g u w ↔ c s(u, v) = c s(u, w))

/-- At each subcubic vertex, the colours occurring there can be relabelled by three residues
without changing which incident edges have equal colours. -/
theorem exists_local_trits {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ u, deg G u ≤ 3) (c : Sym2 (Fin n) → Fin k) :
    ∃ g, StarEquivalent G c g := by
  classical
  let palette (u : Fin n) : Finset (Fin k) :=
    (Finset.univ.filter (G.Adj u)).image fun w => c s(u, w)
  have hsize (u : Fin n) : (palette u).card ≤ 3 :=
    Finset.card_image_le.trans (hdeg u)
  let label (u : Fin n) : ↥(palette u) ↪ ZMod 3 :=
    (palette u).equivFin.toEmbedding.trans (Fin.castLEEmb (hsize u))
  have mem (u v : Fin n) (h : G.Adj u v) : c s(u, v) ∈ palette u :=
    Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩, rfl⟩
  refine ⟨fun u v => if h : G.Adj u v then label u ⟨c s(u, v), mem u v h⟩ else 0, ?_⟩
  intro u v w huv huw
  simp only [dite_eq_left huv, dite_eq_left huw]
  exact ⟨fun h => congrArg Subtype.val ((label u).injective h),
    fun h => congrArg (label u) (Subtype.ext h)⟩

end SubcubicLocallyIrregular
