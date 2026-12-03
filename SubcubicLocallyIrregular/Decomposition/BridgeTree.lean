import SubcubicLocallyIrregular.Decomposition.NonbridgeCore

/-!
# The tree of nonbridge components

Contracting the components after bridge deletion gives a tree. Its oriented edges lift uniquely
to oriented bridges, so adjacent bags can exchange states along well-defined original edges. See
Section 4 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- The spanning subgraph left by deleting every bridge. -/
abbrev bridgeCore {V : Type*} (G : SimpleGraph V) := G.deleteEdges {e | G.IsBridge e}

/-- The connected component of a vertex after deleting all bridges. -/
abbrev bagOf {V : Type*} (G : SimpleGraph V) := (bridgeCore G).connectedComponentMk

/-- The graph on nonbridge components with edges induced by the original graph. -/
def bridgeTree {V : Type*} (G : SimpleGraph V) := G.map (bagOf G)

/-- The graph of nonbridge components is a tree. Each of its oriented edges
specifies exactly one oriented edge of the original graph. -/
structure BridgeTreeFacts {V : Type*} (G : SimpleGraph V) : Prop where
  tree : (bridgeTree G).IsTree
  lift : ∀ ⦃a b⦄, (bridgeTree G).Adj a b →
    ∃! e : V × V, G.Adj e.1 e.2 ∧ bagOf G e.1 = a ∧ bagOf G e.2 = b
  internal : ∀ ⦃u v⦄, G.Adj u v → bagOf G u = bagOf G v → (bridgeCore G).Adj u v

private theorem core_le_delete_bridge {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (hb : G.IsBridge e) : bridgeCore G ≤ G.deleteEdges {e} := by
  intro u v huv
  obtain ⟨hadj, hkeep⟩ := SimpleGraph.deleteEdges_adj.mp huv
  refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj, ?_⟩
  intro he
  obtain rfl := Set.mem_singleton_iff.mp he
  exact hkeep hb

private theorem crossing_isBridge {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hne : bagOf G u ≠ bagOf G v) : G.IsBridge s(u, v) := by
  by_contra hnb
  apply hne
  apply SimpleGraph.ConnectedComponent.sound
  exact (show (bridgeCore G).Adj u v from SimpleGraph.deleteEdges_adj.mpr ⟨huv, hnb⟩).reachable

private theorem bags_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) : (bridgeTree G).Reachable (bagOf G u) (bagOf G v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons x y z hxy _ ih =>
    by_cases he : bagOf G x = bagOf G y
    · rw [he]
      exact ih
    · exact (SimpleGraph.map_adj_apply' hxy he).reachable.trans ih

private theorem bridge_of_crossing {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hne : bagOf G u ≠ bagOf G v) :
    (bridgeTree G).IsBridge s(bagOf G u, bagOf G v) := by
  have hb := crossing_isBridge huv hne
  let D := G.deleteEdges {s(u, v)}
  let f : (bridgeCore G).ConnectedComponent → D.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (.ofLE (core_le_delete_bridge hb))
  let Q := (bridgeTree G).deleteEdges {s(bagOf G u, bagOf G v)}
  have same {a b} (hab : Q.Adj a b) : f a = f b := by
    obtain ⟨hadj, hkeep⟩ := SimpleGraph.deleteEdges_adj.mp hab
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hadj
    change D.connectedComponentMk x = D.connectedComponentMk y
    apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩
    intro he
    exact hkeep (congrArg (Sym2.map (bagOf G)) (Set.mem_singleton_iff.mp he))
  have along {a b} (p : Q.Walk a b) : f a = f b := by
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (same hadj).trans ih
  apply SimpleGraph.isBridge_iff.mpr
  rintro ⟨p⟩
  exact (SimpleGraph.isBridge_iff.mp hb) (SimpleGraph.ConnectedComponent.exact (along p))

private theorem crossing_unique {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (huv : G.Adj u v) (hne : bagOf G u ≠ bagOf G v) (hxy : G.Adj x y)
    (hx : bagOf G x = bagOf G u) (hy : bagOf G y = bagOf G v) : x = u ∧ y = v := by
  have hb := crossing_isBridge huv hne
  by_cases he : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp he with h | ⟨hxv, _⟩
    · exact h
    · exact (hne (hx.symm.trans (congrArg (bagOf G) hxv))).elim
  · have hx' := (SimpleGraph.ConnectedComponent.exact hx.symm).mono (core_le_delete_bridge hb)
    have hy' := (SimpleGraph.ConnectedComponent.exact hy).mono (core_le_delete_bridge hb)
    have hadj : (G.deleteEdges {s(u, v)}).Adj x y :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩
    exact ((SimpleGraph.isBridge_iff.mp hb) (hx'.trans (hadj.reachable.trans hy'))).elim

/-- For a connected graph the nonbridge components form a tree and each oriented tree edge has a
unique oriented lift. -/
theorem bridge_tree_facts {V : Type*} {G : SimpleGraph V} (h : G.Connected) :
    BridgeTreeFacts G := by
  let : Nonempty V := h.nonempty
  have hc : (bridgeTree G).Connected := by
    refine { preconnected := ?_ }
    intro a b
    exact SimpleGraph.ConnectedComponent.ind₂ (β := (bridgeTree G).Reachable)
      (fun u v => bags_reachable (h u v)) a b
  refine ⟨{ connected := hc, isAcyclic := ?_ }, ?_, ?_⟩
  · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    intro a b hab
    obtain ⟨hne, u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hab
    exact bridge_of_crossing huv hne
  · intro a b hab
    obtain ⟨hne, u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hab
    refine ⟨(u, v), ⟨huv, rfl, rfl⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hxy, hx, hy⟩
    obtain ⟨rfl, rfl⟩ := crossing_unique huv hne hxy hx hy
    rfl
  · intro u v huv he
    refine SimpleGraph.deleteEdges_adj.mpr ⟨huv, ?_⟩
    intro hb
    exact (SimpleGraph.isBridge_iff.mp hb) <|
      (SimpleGraph.ConnectedComponent.exact he).mono (core_le_delete_bridge hb)

end SubcubicLocallyIrregular
