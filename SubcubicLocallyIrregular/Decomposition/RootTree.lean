import Mathlib

/-!
# Parents in a rooted tree

Choose the predecessor on the unique path from the root. Distance decreases by one toward the
root, providing the order in which to propagate bridge responses. See Section 5 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- In a rooted tree each vertex except the root has one adjacent predecessor,
and every edge goes between a vertex and its predecessor. -/
structure TreeParents {V : Type*} (Q : SimpleGraph V) (r : V) where
  parent : V → V
  root : parent r = r
  step : ∀ ⦃v⦄, v ≠ r → Q.Adj v (parent v) ∧ Q.dist r v = Q.dist r (parent v) + 1
  orient : ∀ ⦃v w⦄, Q.Adj v w → parent v = w ∨ parent w = v

/-- Every tree rooted at a chosen vertex has parents moving one step closer to that root. -/
theorem exists_tree_parents {V : Type*} {Q : SimpleGraph V} (h : Q.IsTree) (r : V) :
    Nonempty (TreeParents Q r) := by
  classical
  choose path hpath hlen using h.connected.exists_path_of_dist r
  refine ⟨⟨fun v => (path v).penultimate, ?_, ?_, ?_⟩⟩
  · simp [SimpleGraph.Walk.penultimate, hlen]
  · intro v hv
    have hn : ¬(path v).Nil := SimpleGraph.Walk.not_nil_of_ne hv.symm
    refine ⟨(SimpleGraph.Walk.adj_penultimate hn).symm, ?_⟩
    have hshort := SimpleGraph.length_eq_dist_of_subwalk (hlen v) (path v).isSubwalk_rfl.dropLast
    rw [← hshort, ← hlen, SimpleGraph.Walk.length_dropLast_add_one hn]
  · intro v w hvw
    by_cases hw : w ∈ (path v).support
    · exact Or.inl (h.isAcyclic.eq_penultimate_of_adj_end (hpath v) hvw hw).symm
    · have hv := h.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
          (hpath w) (hpath v) hvw.symm hw
      exact Or.inr (h.isAcyclic.eq_penultimate_of_adj_end (hpath w) hvw.symm hv).symm

end SubcubicLocallyIrregular
