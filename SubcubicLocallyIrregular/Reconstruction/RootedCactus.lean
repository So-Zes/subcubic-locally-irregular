import SubcubicLocallyIrregular.Ports.CycleTables
import SubcubicLocallyIrregular.Ports.BinaryTreeResponses
import SubcubicLocallyIrregular.Ports.RingRows
import SubcubicLocallyIrregular.Reconstruction.CycleBagResponse

/-!
# Reconstructing from an eligible cycle root

A point or nonroot cycle offers a binary response to its parent. Close the distinguished root
cycle and choose compatible states down the bridge tree to obtain a three-colouring. See Section
7 of the paper.
-/

namespace SubcubicLocallyIrregular

open Ports

/-- Give every incidence at a removed cubic centre the red hue and its full red multiplicity. -/
private abbrev centres {V : Type*} {G : SimpleGraph V} {I : Set V}
    (hc : CactusComplement G I) (v : I) : StarRow G v.val := cubic_mono_row (hc.cubic v.property) 2

/-- A local spoke links to a cubic red centre, or a local binary port avoids the prescribed remote
count. -/
private def permits : Option (Fin 3) → Port → Prop
  | none, p => p.hue = 2 ∧ p.extra ≠ 2
  | some d, p => p.hue ≠ 2 ∧ p.extra ≠ d

private instance (d : Option (Fin 3)) (p : Port) : Decidable (permits d p) := by
  cases d <;> unfold permits <;> infer_instance

open Classical in
/-- The exterior neighbour calls for a red spoke if it is a centre and otherwise supplies its
bag's binary count. -/
private noncomputable def demand {V : Type*} {G : SimpleGraph V} {I : Set V}
    (d : CactusBag G I → Fin 3) (v : V) : Option (Fin 3) :=
  if hv : v ∈ I then none else some (d (bagOf (InsideGraph G I) ⟨v, hv⟩))

/-- The port at one edge of an enumerated star, computed from all its incident hues. -/
private def singletonPort {m : ℕ} (c : Fin m → Hue) (i : Fin m) : Port :=
  ⟨c i, Fin.ofNat 3 ((Finset.univ.filter (fun j => c j = c i)).card - 1)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem singleton_colours {m : ℕ} (hm : m ≤ 3) : ∀ (j : Fin m) (d : Fin m → Option (Fin 3)),
    ∃ c : Fin m → Hue, c j ≠ 2 ∧ ∀ i, i ≠ j → permits (d i) (singletonPort c i) := by
  interval_cases m <;> decide +kernel

private theorem singleton_row {V : Type*} [Finite V] {G : SimpleGraph V} {x p : V}
    (hd : (G.neighborSet x).ncard ≤ 3) (hp : G.Adj x p) (d : V → Option (Fin 3)) :
    ∃ row : StarRow G x, (row.get p).hue ≠ 2 ∧
      ∀ y, G.Adj x y → y ≠ p → permits (d y) (row.get y) := by
  classical
  let N := G.neighborSet x
  let := Fintype.ofFinite N
  let m := Fintype.card N
  have hm : m ≤ 3 := calc
    m = Nat.card N := Nat.card_eq_fintype_card.symm
    _ = N.ncard := Nat.card_coe_set_eq N
    _ ≤ 3 := hd
  let e := (Fintype.equivFin N).symm
  let emb : Fin m ↪ V := ⟨fun i => (e i).val, Subtype.coe_injective.comp e.injective⟩
  have enum (y : V) : G.Adj x y ↔ y ∈ Set.range emb := by
    constructor
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
    · rintro ⟨i, rfl⟩
      exact (e i).property
  let j := e.symm ⟨p, hp⟩
  have hj : emb j = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
  obtain ⟨c, hc, ha⟩ := singleton_colours hm j (fun i => d (emb i))
  have counts (i : Fin m) : (singletonPort c i).extra.val + 1 =
      {t | (singletonPort c t).hue = (singletonPort c i).hue}.ncard := by
    let s := Finset.univ.filter (fun t => c t = c i)
    have heq : (s : Set (Fin m)) = {t | (singletonPort c t).hue = (singletonPort c i).hue} := by
      ext t
      simp [s, singletonPort]
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, by simp [s]⟩
    have hle : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Fintype.card_fin m)
    rw [← heq, Set.ncard_coe_finset]
    change (s.card - 1) % 3 + 1 = s.card
    omega
  obtain ⟨row, hr⟩ := star_row_of_ports emb enum (singletonPort c) counts
  refine ⟨row, ?_, ?_⟩
  · rw [← hj, hr]
    exact hc
  · intro y hy hne
    obtain ⟨i, rfl⟩ := (enum y).mp hy
    rw [hr]
    exact ha i (fun hi => hne ((congrArg emb hi).trans hj))

/-- Apply a permutation to every hue in a vertex row while preserving its counts. -/
private def hueRow {V : Type*} {G : SimpleGraph V} {x : V} (π : Hue ≃ Hue) (s : StarRow G x) :
    StarRow G x where
  get v := ⟨π (s.get v).hue, (s.get v).extra⟩
  count v hv := by simpa only [EmbeddingLike.apply_eq_iff_eq] using s.count v hv

/-- Permute the hues of a bag by a permutation fixing red, preserving its links to the centre
rows. -/
private def hueState {V : Type*} {G : SimpleGraph V} {I : Set V} {hc : CactusComplement G I}
    {b : CactusBag G I} (s : BagState G I (centres hc) b) (π : Hue ≃ Hue) (hπ : π 2 = 2) :
    BagState G I (centres hc) b where
  row x := hueRow π (s.row x)
  inner x y h := ⟨congrArg π (s.inner x y h).1, (s.inner x y h).2⟩
  fixed x y h := ⟨(congrArg π (s.fixed x y h).1).trans hπ, (s.fixed x y h).2⟩

private theorem hueState_view {V : Type*} {G : SimpleGraph V} {I : Set V} {hc : CactusComplement G I}
    {b w : CactusBag G I} (s : BagState G I (centres hc) b) (π : Hue ≃ Hue) (hπ : π 2 = 2)
    (facts : BridgeTreeFacts (InsideGraph G I)) (hw : (bridgeTree (InsideGraph G I)).Adj b w) :
    (hueState s π hπ).view facts w = ⟨π (s.view facts w).hue, (s.view facts w).extra⟩ := by
  classical
  simp [BagState.view, hw, hueState, hueRow]

private theorem point_state {V : Type*} [Finite V] {G : SimpleGraph V} {I : Set V}
    (hc : CactusComplement G I) (hd : ∀ x, (G.neighborSet x).ncard ≤ 3)
    (facts : BridgeTreeFacts (InsideGraph G I)) {b t : CactusBag G I}
    (ht : (bridgeTree (InsideGraph G I)).Adj b t) (hs : b.supp.Subsingleton)
    (d : CactusBag G I → Fin 3) : ∃ s : BagState G I (centres hc) b,
      (s.view facts t).hue ≠ 2 ∧ ∀ w, (bridgeTree (InsideGraph G I)).Adj b w → w ≠ t →
        (s.view facts w).hue ≠ 2 ∧ (s.view facts w).extra ≠ d w := by
  classical
  let parentEdge := facts.ends ht
  let base : b.supp := ⟨parentEdge.val.1, parentEdge.property.2.1⟩
  let y := parentEdge.val.2
  have hparent : G.Adj base.val.val y.val := parentEdge.property.1
  obtain ⟨r, hparentHue, hr⟩ := singleton_row (hd base.val.val) hparent (demand d)
  have eqbase (x : b.supp) : x = base := Subtype.ext (hs x.property base.property)
  let rows (x : b.supp) : StarRow G x.val.val := (eqbase x).symm ▸ r
  have rows_get (x : b.supp) (u : V) : (rows x).get u = r.get u := by
    obtain rfl := eqbase x
    rfl
  let state : BagState G I (centres hc) b := {
    row := rows
    inner := by
      intro x z hxz
      obtain rfl := (eqbase z).trans (eqbase x).symm
      exact (hxz.ne rfl).elim
    fixed := by
      intro x z hxz
      have hne : z.val ≠ y.val := fun e => y.property (e ▸ z.property)
      have hz := hr z.val (eqbase x ▸ hxz) hne
      rw [rows_get]
      change (r.get z.val).hue = 2 ∧ (r.get z.val).extra ≠ 2
      simpa only [demand, dite_eq_left z.property, permits] using hz }
  have view (w) (hw : (bridgeTree (InsideGraph G I)).Adj b w) :
      state.view facts w = r.get (facts.ends hw).val.2.val := by
    simp only [BagState.view, dite_eq_left hw]
    exact rows_get _ _
  refine ⟨state, ?_, ?_⟩
  · rw [view t ht]
    exact hparentHue
  · intro w hw hwt
    let edge := facts.ends hw
    let x : b.supp := ⟨edge.val.1, edge.property.2.1⟩
    have hne : edge.val.2.val ≠ y.val := by
      intro e
      have hh : edge.val.2 = y := Subtype.ext e
      exact hwt (edge.property.2.2.symm.trans ((congrArg (bagOf (InsideGraph G I)) hh).trans
        parentEdge.property.2.2))
    have hadj : G.Adj x.val.val edge.val.2.val := edge.property.1
    have hz := hr edge.val.2.val (eqbase x ▸ hadj) hne
    rw [view w hw]
    simpa only [demand, dite_eq_right edge.val.2.property, edge.property.2.2, permits] using hz

/-- Use binary responses along the bridges and close the distinguished cycle. -/
theorem separableWith_of_good_cycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ u, deg G u ≤ 3) {I : Set (Fin n)} (hc : CactusComplement G I)
    {b : CactusBag G I} (h : GoodRoot b) (hcycle : Ports.CycleLaw) :
    SeparableWith G 3 := by
  classical
  let J := InsideGraph G I
  let Q := bridgeTree J
  let A (v : CactusBag G I) := BagState G I (centres hc) v
  have degree (v : Fin n) : (G.neighborSet v).ncard ≤ 3 := by
    let neighbors := Finset.univ.filter (G.Adj v)
    have he : (neighbors : Set (Fin n)) = G.neighborSet v := by ext; simp [neighbors]
    rw [← he, Set.ncard_coe_finset]
    exact hdeg v
  let facts := bridge_tree_facts hc.connected
  obtain ⟨P⟩ := exists_tree_parents facts.tree b
  let extend (v : CactusBag G I) (d : {w // P.Child v w} → Fin 3) (w : CactusBag G I) :=
    if hw : P.Child v w then d ⟨w, hw⟩ else 0
  have child_edge {v w} (hw : P.Child v w) : Q.Adj v w := hw.2 ▸ (P.step hw.1).1.symm
  have parent_not_child (v) (hv : v ≠ b) : ¬P.Child v (P.parent v) := by
    intro hw
    have h1 := (P.step hv).2
    have h2 := (P.step hw.1).2
    rw [hw.2] at h2
    omega
  have rootResponse (d : {w // P.Child b w} → Fin 3) : ∃ s : A b,
      ∀ w : {w // P.Child b w}, (s.view facts w.val).hue ≠ 2 ∧ (s.view facts w.val).extra ≠ d w := by
    obtain ⟨⟨t, ht⟩, k, ⟨iso⟩, hg⟩ := h
    obtain ⟨s, hs⟩ := cycle_bag_state hc degree facts ht iso (extend b d)
      (hg.elim Or.inl (fun hr => Or.inr (Or.inr hr))) hcycle
    refine ⟨s, fun w => ?_⟩
    simpa only [extend, dite_eq_left w.property] using hs w.val (child_edge w.property)
  have pushResponse (v) (hv : v ≠ b) (d : {w // P.Child v w} → Fin 3) : ∃ e : Fin 3,
      ∀ c : Hue, c ≠ 2 → ∃ s : A v, s.view facts (P.parent v) = ⟨c, e⟩ ∧
        ∀ w : {w // P.Child v w}, (s.view facts w.val).hue ≠ 2 ∧ (s.view facts w.val).extra ≠ d w := by
    let D := extend v d
    have hp := (P.step hv).1
    have hp0 : D (P.parent v) = 0 := dite_eq_right (parent_not_child v hv)
    obtain ⟨s, hpar, hs⟩ : ∃ s : A v, (s.view facts (P.parent v)).hue ≠ 2 ∧
        ∀ w, Q.Adj v w → w ≠ P.parent v →
          (s.view facts w).hue ≠ 2 ∧ (s.view facts w).extra ≠ D w := by
      rcases core_bag_is_cycle hc.core v with hsing | ⟨k, ⟨iso⟩⟩
      · exact point_state hc degree facts hp hsing D
      · obtain ⟨s, hs⟩ := cycle_bag_state hc degree facts hp iso D
          (Or.inr (Or.inl (by rw [hp0]; decide))) hcycle
        exact ⟨s, (hs _ hp).1, fun w hw _ => hs w hw⟩
    refine ⟨(s.view facts (P.parent v)).extra, ?_⟩
    intro c hbin
    let π := Equiv.swap (s.view facts (P.parent v)).hue c
    have hπ : π 2 = 2 := Equiv.swap_apply_of_ne_of_ne hpar.symm hbin.symm
    refine ⟨hueState s π hπ, ?_, fun w => ?_⟩
    · rw [hueState_view s π hπ facts hp]
      simp [π]
    · have hw := child_edge w.property
      have hne : w.val ≠ P.parent v := fun he => parent_not_child v hv (he ▸ w.property)
      obtain ⟨hcol, hdegree⟩ := hs w.val hw hne
      rw [hueState_view s π hπ facts hw]
      refine ⟨fun he => hcol (π.injective (he.trans hπ.symm)), ?_⟩
      simpa only [D, extend, dite_eq_left w.property] using hdegree
  obtain ⟨f, hf⟩ := binary_tree_responses P (A := A) (fun _ s w => s.view facts w)
    rootResponse pushResponse
  exact separableWith_of_bag_states hc.independent facts (centres hc) f hf

end SubcubicLocallyIrregular
