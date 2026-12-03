import SubcubicLocallyIrregular.FinStatement

/-!
# Cycles after bridge deletion

The cycle through any nonbridge survives deletion of all bridges. Consequently each edge inside
a remaining component still belongs to a cycle. See Section 4 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- Every edge surviving the deletion of all bridges still belongs to a cycle. -/
theorem not_isBridge_in_core {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : (G.deleteEdges {e | G.IsBridge e}).Adj u v) :
    ¬(G.deleteEdges {e | G.IsBridge e}).IsBridge s(u, v) := by
  classical
  obtain ⟨huv, hn⟩ := SimpleGraph.deleteEdges_adj.mp h
  have hnb : ¬G.IsBridge s(u, v) := hn
  obtain ⟨w, p, hp, he⟩ := SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp
    ⟨huv, SimpleGraph.isBridge_iff.not_left.mp hnb⟩
  have avoids (e : Sym2 V) (hmem : e ∈ p.edges) : ¬G.IsBridge e :=
    fun hb => hb.notMem_edges_of_isCycle hp hmem
  intro hb
  apply hb.notMem_edges_of_isCycle (hp.toDeleteEdges G {e | G.IsBridge e} avoids)
  simpa only [SimpleGraph.Walk.toDeleteEdges, SimpleGraph.Walk.edges_transfer] using he

end SubcubicLocallyIrregular
