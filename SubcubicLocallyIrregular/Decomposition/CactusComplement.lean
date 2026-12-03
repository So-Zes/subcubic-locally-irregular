import SubcubicLocallyIrregular.Decomposition.NoncutCubic

/-!
# Independent cubic centres with connected cactus complement

Enlarge a nonseparating independent set of cubic vertices while possible. In its connected
complement a vertex of nonbridge degree three would allow a further enlargement. See Section 4
of the paper.
-/

namespace SubcubicLocallyIrregular

/-- Removing an independent set of cubic centres leaves a connected graph
whose nonbridge components have maximum degree two. -/
structure CactusComplement {V : Type*} (G : SimpleGraph V) (I : Set V) : Prop where
  independent : ∀ ⦃u v⦄, u ∈ I → v ∈ I → ¬G.Adj u v
  cubic : ∀ ⦃u⦄, u ∈ I → (G.neighborSet u).ncard = 3
  connected : (G.induce Iᶜ).Connected
  core : ∀ u, (((G.induce Iᶜ).deleteEdges {e | (G.induce Iᶜ).IsBridge e}).neighborSet u).ncard ≤ 2

universe u

/-- In a connected subcubic graph the nonbridge core has degree at most two either already or
after deleting a nonempty independent set of cubic vertices with connected complement. -/
theorem exists_cactus_complement {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdeg : ∀ u, (G.neighborSet u).ncard ≤ 3) :
    (∀ u, ((G.deleteEdges {e | G.IsBridge e}).neighborSet u).ncard ≤ 2) ∨
      ∃ I : Set V, I.Nonempty ∧ CactusComplement G I := by
  classical
  have saturated {W : Type u} [Finite W] (J : SimpleGraph W) (z : W)
      (hdegJ : (J.neighborSet z).ncard ≤ 3)
      (hz : 2 < ((J.deleteEdges {e | J.IsBridge e}).neighborSet z).ncard) :
      (J.neighborSet z).ncard = 3 ∧ ∀ w, J.Adj z w → ¬J.IsBridge s(z, w) := by
    let K := J.deleteEdges {e | J.IsBridge e}
    change 2 < (K.neighborSet z).ncard at hz
    have hsub : K.neighborSet z ⊆ J.neighborSet z := fun _ h => (J.deleteEdges_le _) h
    have hle := Set.ncard_le_ncard hsub
    have he := Set.eq_of_subset_of_ncard_le hsub (by omega)
    refine ⟨by omega, fun w hw => ?_⟩
    have hk : K.Adj z w := he.ge (show w ∈ J.neighborSet z from hw)
    exact (SimpleGraph.deleteEdges_adj.mp hk).2
  by_cases hgood : ∀ u, ((G.deleteEdges {e | G.IsBridge e}).neighborSet u).ncard ≤ 2
  · exact Or.inl hgood
  right
  obtain ⟨z, hz⟩ := Classical.not_forall.mp hgood
  obtain ⟨hz3, hzn⟩ := saturated G z (hdeg _) (lt_of_not_ge hz)
  let A : Set (Set V) := {I | I.Nonempty ∧
    (∀ ⦃x y⦄, x ∈ I → y ∈ I → ¬G.Adj x y) ∧
    (∀ ⦃x⦄, x ∈ I → (G.neighborSet x).ncard = 3) ∧ (G.induce Iᶜ).Connected}
  have hA : ({z} : Set V) ∈ A := by
    refine ⟨Set.singleton_nonempty z, ?_, ?_, connected_delete_of_cubic_nonbridges hconn hz3 hzn⟩
    · intro x y hx hy
      rw [show x = z from hx, show y = z from hy]
      exact G.irrefl
    · rintro x (rfl : x = z)
      exact hz3
  obtain ⟨I, hm⟩ := (Set.toFinite A).exists_maximal ⟨{z}, hA⟩
  obtain ⟨hI, hi, hc, hconnI⟩ := hm.1
  refine ⟨I, hI, hi, hc, hconnI, ?_⟩
  intro v
  by_contra! hv
  let J := G.induce Iᶜ
  change 2 < ((J.deleteEdges {e | J.IsBridge e}).neighborSet v).ncard at hv
  have hs : Subtype.val '' (J.neighborSet v) ⊆ G.neighborSet v.val := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hcard : (Subtype.val '' (J.neighborSet v)).ncard = (J.neighborSet v).ncard :=
    Set.ncard_image_of_injective _ Subtype.coe_injective
  have hjle : (J.neighborSet v).ncard ≤ (G.neighborSet v.val).ncard := by
    rw [← hcard]
    exact Set.ncard_le_ncard hs
  obtain ⟨hv3, hvn⟩ := saturated J v (hjle.trans (hdeg _)) hv
  have he := Set.eq_of_subset_of_ncard_le hs (by rw [hcard, hv3]; exact hdeg _)
  have hfree (w : V) (ha : G.Adj v.val w) : w ∉ I := by
    obtain ⟨x, _, rfl⟩ := he.ge (show w ∈ G.neighborSet v.val from ha)
    exact x.property
  have hgc : (G.neighborSet v.val).ncard = 3 := by rw [← he, hcard, hv3]
  have hrem := connected_delete_of_cubic_nonbridges hconnI hv3 hvn
  let f : J.induce ({v}ᶜ : Set _) →g G.induce (insert v.val I)ᶜ :=
    { toFun := fun a => ⟨a.val.val, fun hm => (Set.mem_insert_iff.mp hm).elim
        (fun h => a.property (Subtype.ext h)) a.val.property⟩
      map_rel' := fun h => h }
  have hf : Function.Surjective f := by
    rintro ⟨w, hw⟩
    have hwI : w ∉ I := fun h => hw (Set.mem_insert_of_mem _ h)
    have hwv : w ≠ v.val := fun h => hw (Set.mem_insert_iff.mpr (Or.inl h))
    exact ⟨⟨⟨w, hwI⟩, fun h => hwv (congrArg Subtype.val h)⟩, rfl⟩
  have hnew : insert v.val I ∈ A := by
    refine ⟨Set.insert_nonempty _ _, ?_, ?_, hrem.map f hf⟩
    · intro x y hx hy
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact G.irrefl
        · exact fun ha => hfree _ ha hy
      · rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact fun ha => hfree _ ha.symm hx
        · exact hi hx hy
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hgc
      · exact hc hx
  exact v.property (hm.2 hnew (Set.subset_insert _ _) (Set.mem_insert _ _))

end SubcubicLocallyIrregular
