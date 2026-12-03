import SubcubicLocallyIrregular.Decomposition.BridgeTree

/-!
# Numbering a nontrivial bag as a cycle

A connected nonbridge component of maximum degree two either has a single vertex or is a simple
cycle. Its cyclic numbering lets us apply the cycle tables to the original vertices. See Section
4 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- Each nonsingleton nonbridge bag in a cactus can be numbered cyclically. -/
theorem core_bag_is_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (hd : ∀ v, ((bridgeCore G).neighborSet v).ncard ≤ 2)
    (B : (bridgeCore G).ConnectedComponent) :
    B.supp.Subsingleton ∨ ∃ k : ℕ, Nonempty
      ((SimpleGraph.cycleGraph (k + 3)) ≃g (bridgeCore G).induce B.supp) := by
  classical
  by_cases hs : B.supp.Subsingleton
  · exact Or.inl hs
  right
  let H := (bridgeCore G).induce B.supp
  have hH : H.Connected := B.connected_toSimpleGraph
  let : Nontrivial B.supp := (Set.not_subsingleton_iff.mp hs).coe_sort
  obtain ⟨x⟩ := hH.nonempty
  obtain ⟨y, hxy⟩ := hH.preconnected.exists_adj_of_nontrivial x
  have huv : (bridgeCore G).Adj x.val y.val := hxy
  obtain ⟨_, p, hp, he⟩ := SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp
    ⟨huv, SimpleGraph.isBridge_iff.not_left.mp (not_isBridge_in_core huv)⟩
  have hxs := p.fst_mem_support_of_mem_edges he
  have hsup : ∀ z ∈ p.support, z ∈ B.supp := by
    intro z hz
    exact (SimpleGraph.ConnectedComponent.sound (p.reachable_of_mem_support hxs hz)).symm.trans
      x.property
  let k := p.length - 3
  have hlen : p.length = k + 3 := by
    have := hp.three_le_length
    dsimp [k]
    omega
  let C := SimpleGraph.cycleGraph (k + 3)
  obtain ⟨f⟩ : C.IsContained H := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mpr
    ⟨_, p.induce B.supp hsup, SimpleGraph.Walk.isCycle_induce.mpr hp, by simpa using hlen⟩
  have hdegH (v : B.supp) : (H.neighborSet v).ncard ≤ 2 := by
    have hsub : Subtype.val '' (H.neighborSet v) ⊆ (bridgeCore G).neighborSet v.val := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    rw [← Set.ncard_image_of_injective (H.neighborSet v) Subtype.coe_injective]
    exact (Set.ncard_le_ncard hsub).trans (hd _)
  have hfull (i : Fin (k + 3)) : f '' (C.neighborSet i) = H.neighborSet (f i) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨w, hw, rfl⟩
      exact f.toHom.map_adj hw
    · have hc : (C.neighborSet i).ncard = 2 := by
        rw [SimpleGraph.ncard_neighborSet]
        exact SimpleGraph.cycleGraph_degree_three_le
      rw [Set.ncard_image_of_injective _ (show Function.Injective f from f.injective), hc]
      exact hdegH _
  have along {a b : B.supp} (w : H.Walk a b) : a ∈ Set.range f → b ∈ Set.range f := by
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      rintro ⟨i, rfl⟩
      obtain ⟨j, _, hj⟩ := (hfull i).ge hadj
      exact ih ⟨j, hj⟩
  have hsurj : Function.Surjective f := fun b => along (hH (f 0) b).some ⟨0, rfl⟩
  refine ⟨k, ⟨{ toEquiv := Equiv.ofBijective f ⟨f.injective, hsurj⟩, map_rel_iff' := ?_ }⟩⟩
  intro i j
  change H.Adj (f i) (f j) ↔ C.Adj i j
  refine ⟨fun h => ?_, f.toHom.map_adj⟩
  obtain ⟨t, ht, heq⟩ := (hfull i).ge h
  exact f.injective heq ▸ ht

end SubcubicLocallyIrregular
