import SubcubicLocallyIrregular.FinStatement
import SubcubicLocallyIrregular.Statement

/-!
# Transport between the two formulations

Section 8 of the paper compares colour classes on an arbitrary finite vertex type with
neighbour counts on numbered vertices. A graph isomorphism identifies corresponding colour
classes. On numbered vertices, extending a colouring to nonedges preserves every colour degree.
-/

namespace SubcubicLocallyIrregular

open Classical

/-- Pulling an edge-colouring back along a graph isomorphism preserves local irregularity
in every colour class. -/
private theorem coloring_pullback {V W κ : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) {c : H.edgeSet → κ}
    (hc : IsLocallyIrregularEdgeColoring H c) :
    IsLocallyIrregularEdgeColoring G (c ∘ f.mapEdgeSet) := by
  intro i
  let e : colorClass G (c ∘ f.mapEdgeSet) i ≃g colorClass H c i :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by
        intro u v
        rw [colorClass_adj, colorClass_adj]
        constructor
        · rintro ⟨h, he⟩
          exact ⟨f.map_rel_iff.mp h, he⟩
        · rintro ⟨h, he⟩
          exact ⟨f.map_rel_iff.mpr h, he⟩ }
  intro u v h he
  exact hc i (e.map_rel_iff.mpr h) ((e.degree_eq u).trans (he.trans (e.degree_eq v).symm))

/-- If a colouring of all unordered pairs agrees on the edges with an edge-colouring,
its neighbour counts are exactly the degrees in the corresponding colour classes. -/
private theorem colorDeg_eq_colorClass_degree {n k : ℕ} (G : SimpleGraph (Fin n))
    (d : Sym2 (Fin n) → Fin k) (c : G.edgeSet → Fin k) (agrees : ∀ z, d z.val = c z)
    (i : Fin k) (u : Fin n) : colorDeg G d i u = (colorClass G c i).degree u := by
  classical
  rw [colorDeg, SimpleGraph.degree]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
    colorClass_adj]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h, (agrees ⟨s(u, v), h⟩).symm.trans he⟩
  · rintro ⟨h, he⟩
    exact ⟨h, (agrees ⟨s(u, v), h⟩).trans he⟩

/-- A colouring of unordered pairs separates edge ends precisely when its restriction to
the edges has locally irregular colour classes. -/
private theorem separates_iff_coloring {n k : ℕ} (G : SimpleGraph (Fin n))
    (d : Sym2 (Fin n) → Fin k) (c : G.edgeSet → Fin k) (agrees : ∀ z, d z.val = c z) :
    Separates G d ↔ IsLocallyIrregularEdgeColoring G c := by
  have counts := colorDeg_eq_colorClass_degree G d c agrees
  constructor
  · intro hd i u v huv
    obtain ⟨h, he⟩ := (colorClass_adj G c i u v).mp huv
    have edgeColor := (agrees ⟨s(u, v), h⟩).trans he
    simpa only [edgeColor, counts] using hd u v h
  · intro hc u v h
    have huv := (colorClass_adj G c (d s(u, v)) u v).mpr ⟨h, (agrees ⟨s(u, v), h⟩).symm⟩
    simpa only [counts] using hc _ huv

/-- A decomposition gives a separating colouring of all unordered pairs. If the original
palette is empty, the graph has no edges, so the constant one-colour assignment suffices. -/
private theorem separable_of_decomposable {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : IsDecomposable G) : ∃ k, SeparableWith G k := by
  classical
  obtain ⟨k, c, hc⟩ := hG
  cases k with
  | zero =>
    exact ⟨1, fun _ => 0, fun u v h => (c ⟨s(u, v), h⟩).elim0⟩
  | succ k =>
    let d : Sym2 (Fin n) → Fin (k + 1) := fun z =>
      if h : z ∈ G.edgeSet then c ⟨z, h⟩ else 0
    have agrees (z : G.edgeSet) : d z.val = c z := by simp [d, z.property]
    exact ⟨k + 1, d, (separates_iff_coloring G d c agrees).2 hc⟩

/-- The theorem on numbered vertices implies the three-colour theorem on any finite
vertex type, by transporting the graph, its edge-colouring, and the degrees in each class. -/
theorem exists_three_coloring_of_targetProp (ht : TargetProp) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hdeg : G.maxDegree ≤ 3) (hG : IsDecomposable G) :
    ∃ c : G.edgeSet → Fin 3, IsLocallyIrregularEdgeColoring G c := by
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let f : H ≃g G := SimpleGraph.Iso.comap e G
  obtain ⟨k, c, hc⟩ := hG
  have hH : IsDecomposable H := ⟨k, c ∘ f.mapEdgeSet, coloring_pullback f hc⟩
  have hHdeg (u : Fin (Fintype.card V)) : deg H u ≤ 3 := by
    calc
      deg H u = H.degree u := by
        rw [deg, SimpleGraph.degree]
        congr 1
        ext v
        simp
      _ = G.degree (f u) := (f.degree_eq u).symm
      _ ≤ 3 := (G.degree_le_maxDegree _).trans hdeg
  obtain ⟨d, hd⟩ := ht _ H hHdeg (separable_of_decomposable H hH)
  let c₃ : H.edgeSet → Fin 3 := fun z => d z.val
  have hc₃ := (separates_iff_coloring H d c₃ (fun _ => rfl)).1 hd
  exact ⟨c₃ ∘ f.symm.mapEdgeSet, coloring_pullback f.symm hc₃⟩

end SubcubicLocallyIrregular
