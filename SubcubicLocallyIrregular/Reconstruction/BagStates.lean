import SubcubicLocallyIrregular.Decomposition.BridgeTree
import SubcubicLocallyIrregular.Reconstruction.RealizeRows

/-!
# Gluing local states on the cactus

Combine the rows at the centres with the rows inside each bag. Each tree edge lifts to a unique
bridge, so its two ports must have equal hues and different multiplicities. These links complete
the colouring of the original graph. See Section 5 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- The graph induced by the vertices outside the set of cubic centres. -/
abbrev InsideGraph {V : Type*} (G : SimpleGraph V) (I : Set V) := G.induce Iᶜ

/-- A connected component left after deleting the bridges of the graph outside the centres. -/
abbrev CactusBag {V : Type*} (G : SimpleGraph V) (I : Set V) :=
  (bridgeCore (InsideGraph G I)).ConnectedComponent

/-- A state at a bag already satisfies every edge inside it and every edge
joining it to a fixed centre. -/
structure BagState {V : Type*} (G : SimpleGraph V) (I : Set V)
    (out : ∀ v : I, Ports.StarRow G v.val) (b : CactusBag G I) where
  row : ∀ x : b.supp, Ports.StarRow G x.val.val
  inner : ∀ x y : b.supp, G.Adj x.val.val y.val.val →
    Ports.link ((row x).get y.val.val) ((row y).get x.val.val)
  fixed : ∀ (x : b.supp) (v : I), G.Adj x.val.val v.val →
    Ports.link ((row x).get v.val) ((out v).get x.val.val)

/-- The ordered endpoints of the unique bridge lifting an oriented tree edge. -/
noncomputable def BridgeTreeFacts.ends {V : Type*} {J : SimpleGraph V}
    (h : BridgeTreeFacts J) {a b} (hQ : (bridgeTree J).Adj a b) :
    {e : V × V // J.Adj e.1 e.2 ∧ bagOf J e.1 = a ∧ bagOf J e.2 = b} :=
  ⟨(h.lift hQ).exists.choose, (h.lift hQ).exists.choose_spec⟩

open Classical in
/-- The port presented by this bag toward an adjacent bag, with a default value away from its
neighbours. -/
noncomputable def BagState.view {V : Type*} {G : SimpleGraph V} {I : Set V}
    {out : ∀ v : I, Ports.StarRow G v.val} {a : CactusBag G I}
    (s : BagState G I out a) (h : BridgeTreeFacts (InsideGraph G I)) (b : CactusBag G I) :
    Ports.Port :=
  if hQ : (bridgeTree (InsideGraph G I)).Adj a b then
    let e := h.ends hQ
    (s.row ⟨e.val.1, e.property.2.1⟩).get e.val.2.val
  else ⟨0, 0⟩

/-- Patch the complete vertex rows from the component states and centres. -/
theorem separableWith_of_bag_states {n : ℕ} {G : SimpleGraph (Fin n)} {I : Set (Fin n)}
    (hind : ∀ ⦃u v⦄, u ∈ I → v ∈ I → ¬G.Adj u v)
    (h : BridgeTreeFacts (InsideGraph G I)) (out : ∀ v : I, Ports.StarRow G v.val)
    (f : ∀ b : CactusBag G I, BagState G I out b)
    (hlink : ∀ a b, (bridgeTree (InsideGraph G I)).Adj a b →
      Ports.link ((f a).view h b) ((f b).view h a)) :
    SeparableWith G 3 := by
  classical
  let J := InsideGraph G I
  let allRows (v : Fin n) : Ports.StarRow G v :=
    if hv : v ∈ I then out ⟨v, hv⟩ else
      let x : (Iᶜ : Set (Fin n)) := ⟨v, hv⟩
      (f (bagOf J x)).row ⟨x, rfl⟩
  have inside {b : CactusBag G I} (x : b.supp) :
      allRows x.val.val = (f b).row x := by
    obtain ⟨x, hx⟩ := x
    change bagOf J x = b at hx
    subst b
    simp only [allRows, dite_eq_right x.property]
  have outside (x : I) : allRows x.val = out x := by
    simp only [allRows, dite_eq_left x.property]
  have port {x y : (Iᶜ : Set (Fin n))} (hxy : J.Adj x y) (hne : bagOf J x ≠ bagOf J y) :
      (f (bagOf J x)).view h (bagOf J y) = (allRows x.val).get y.val := by
    have hQ : (bridgeTree J).Adj (bagOf J x) (bagOf J y) := SimpleGraph.map_adj_apply' hxy hne
    have he : h.ends hQ = ⟨(x, y), hxy, rfl, rfl⟩ := Subtype.ext
      ((h.lift hQ).unique (h.ends hQ).property ⟨hxy, rfl, rfl⟩)
    rw [inside (b := bagOf J x) ⟨x, rfl⟩]
    unfold BagState.view
    split
    · exact congrArg (fun e : {e : (Iᶜ : Set (Fin n)) × (Iᶜ : Set (Fin n)) //
          J.Adj e.1 e.2 ∧ bagOf J e.1 = bagOf J x ∧ bagOf J e.2 = bagOf J y} =>
        ((f (bagOf J x)).row ⟨e.val.1, e.property.2.1⟩).get e.val.2.val) he
    · contradiction
  have fixed {u v : Fin n} (hu : u ∉ I) (hv : v ∈ I) (huv : G.Adj u v) :
      Ports.link ((allRows u).get v) ((allRows v).get u) := by
    let x : (Iᶜ : Set (Fin n)) := ⟨u, hu⟩
    let a : (bagOf J x).supp := ⟨x, rfl⟩
    let y : I := ⟨v, hv⟩
    change Ports.link ((allRows a.val.val).get y.val) ((allRows y.val).get a.val.val)
    rw [inside a, outside y]
    exact (f _).fixed a y huv
  apply Ports.separableWith_of_star_rows allRows
  intro u v huv
  by_cases hu : u ∈ I
  · by_cases hv : v ∈ I
    · exact (hind hu hv huv).elim
    · have hrev := fixed hv hu huv.symm
      exact ⟨hrev.1.symm, hrev.2.symm⟩
  · by_cases hv : v ∈ I
    · exact fixed hu hv huv
    · let x : (Iᶜ : Set (Fin n)) := ⟨u, hu⟩
      let y : (Iᶜ : Set (Fin n)) := ⟨v, hv⟩
      have hxy : J.Adj x y := huv
      by_cases he : bagOf J x = bagOf J y
      · let a : (bagOf J x).supp := ⟨x, rfl⟩
        let b : (bagOf J x).supp := ⟨y, he.symm⟩
        change Ports.link ((allRows a.val.val).get b.val.val) ((allRows b.val.val).get a.val.val)
        rw [inside a, inside b]
        exact (f _).inner a b huv
      · have hh := hlink _ _ (SimpleGraph.map_adj_apply' hxy he)
        rwa [port hxy he, port hxy.symm (Ne.symm he)] at hh

end SubcubicLocallyIrregular
