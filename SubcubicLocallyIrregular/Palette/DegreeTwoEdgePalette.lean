import SubcubicLocallyIrregular.Palette.LocalPalette
import SubcubicLocallyIrregular.Palette.DegreeTwoLabels

/-!
# Three labels for the edges of paths and cycles

In a graph of degree at most two each edge meets at most two other edges. Relabel the vertices
of the line graph to preserve the comparisons between incident edges. See Section 3 of the
paper.
-/

namespace SubcubicLocallyIrregular

/-- Original edge-colour comparisons on a degree-two graph can be preserved with trits. -/
theorem exists_degree_two_edge_palette {n k : ℕ} {H : SimpleGraph (Fin n)}
    (hd : ∀ u, deg H u ≤ 2) (c : Sym2 (Fin n) → Fin k) :
    ∃ d : Sym2 (Fin n) → ZMod 3, StarEquivalent H c (fun u v => d s(u, v)) := by
  classical
  have localBound (e : H.edgeSet) : (H.lineGraph.neighborSet e).ncard ≤ 2 := by
    obtain ⟨⟨u, v⟩, hpair⟩ := Sym2.mk_surjective e.val
    change s(u, v) = e.val at hpair
    let others (w : Fin n) := (H.incidenceFinset w).erase e.val
    have hcard (w : Fin n) (hw : w ∈ e.val) : (others w).card ≤ 1 := by
      have he : e.val ∈ H.incidenceFinset w :=
        SimpleGraph.mem_incidenceFinset.mpr ⟨e.property, hw⟩
      have hdegree : H.degree w ≤ 2 := by
        simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, deg] using hd w
      dsimp only [others]
      rw [Finset.card_erase_of_mem he, SimpleGraph.card_incidenceFinset_eq_degree]
      omega
    have hmap : Set.MapsTo Subtype.val (H.lineGraph.neighborFinset e : Set H.edgeSet)
        (↑(others u ∪ others v) : Set (Sym2 (Fin n))) := by
      intro f hf
      obtain ⟨hne, w, hwe, hwf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp
        ((H.lineGraph.mem_neighborFinset e f).mp hf)
      have hmem : f.val ∈ others w := Finset.mem_erase.mpr
        ⟨fun h => hne (Subtype.ext h.symm),
          SimpleGraph.mem_incidenceFinset.mpr ⟨f.property, hwf⟩⟩
      rw [← hpair, Sym2.mem_iff] at hwe
      rcases hwe with rfl | rfl
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ hmem
    rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree]
    calc
      _ ≤ (others u ∪ others v).card :=
        Finset.card_le_card_of_injOn Subtype.val hmap Subtype.val_injective.injOn
      _ ≤ (others u).card + (others v).card := Finset.card_union_le _ _
      _ ≤ 2 := Nat.add_le_add (hcard u (by simp [← hpair])) (hcard v (by simp [← hpair]))
  obtain ⟨q, hq⟩ := exists_degree_two_labels H.lineGraph localBound (fun e => c e.val)
  refine ⟨fun e => if h : e ∈ H.edgeSet then q ⟨e, h⟩ else 0, ?_⟩
  intro u v w huv huw
  have he : s(u, v) ∈ H.edgeSet := huv
  have hf : s(u, w) ∈ H.edgeSet := huw
  simp only [dite_eq_left he, dite_eq_left hf]
  by_cases h : s(u, v) = s(u, w)
  · obtain rfl := Sym2.congr_right.mp h
    simp
  · apply hq
    exact SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h' => h (congrArg Subtype.val h'), u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

end SubcubicLocallyIrregular
