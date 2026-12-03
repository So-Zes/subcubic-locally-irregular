import SubcubicLocallyIrregular.Reconstruction.LocatedBranches

/-!
# Reconstructing the original vertex rows

Read a realization of the two-mark branch as directed incidences. At each point or triangle pair
the two directions of its edges, then join the centre rows to obtain the global colouring. See
Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular

open Ports

/-- An ordered pair of vertices and the port at the initial vertex of this directed incidence. -/
private abbrev Dart (V : Type*) := V × V × Port
/-- A vertex and its list of neighbours, each paired with the port at the vertex. -/
private abbrev NamedRow (V : Type*) := V × List (V × Port)

/-- Forget the port at each incidence of a named row to recover its list of neighbours. -/
private def rowNames {V : Type*} (e : NamedRow V) := (e.1, e.2.map Prod.fst)
/-- The list of ports in the order of their neighbours in a named row. -/
private def rowPorts {V : Type*} (e : NamedRow V) := e.2.map Prod.snd
/-- Every port in the list has multiplicity equal to the number of occurrences of its hue. -/
private def counted (ps : List Port) : Prop :=
  ∀ p ∈ ps, p.extra.val + 1 = (ps.map Port.hue).count p.hue

/-- The single incidence represented by an optional neighbour and an optional port, when both
occur. -/
private def slots {V : Type*} : Option V → Option Port → List (V × Port)
  | some v, some p => [(v, p)]
  | _, _ => []

private theorem slots_names {V : Type*} {v : Option V} {p : Option Port}
    (h : v.isSome = p.isSome) : (slots v p).map Prod.fst = v.toList := by
  cases v <;> cases p <;> simp_all [slots]

private theorem slots_ports {V : Type*} {v : Option V} {p : Option Port}
    (h : v.isSome = p.isSome) : (slots v p).map Prod.snd = p.toList := by
  cases v <;> cases p <;> simp_all [slots]

/-- The set of directed incidences specified by one vertex and its list of neighbour ports. -/
private def rowDarts {V : Type*} (s : V) (es : List (V × Port)) : Set (Dart V) :=
  {d | d.1 = s ∧ d.2 ∈ es}

private theorem rowDarts_cons {V : Type*} (s : V) (e : V × Port) (es : List (V × Port)) :
    rowDarts s (e :: es) = {(s, e)} ∪ rowDarts s es := by
  ext ⟨x, y⟩
  simp [rowDarts, and_or_left, Prod.mk.injEq]

private theorem rowDarts_append {V : Type*} (s : V) (es fs : List (V × Port)) :
    rowDarts s (es ++ fs) = rowDarts s es ∪ rowDarts s fs := by
  ext ⟨x, y⟩
  simp [rowDarts, and_or_left]

private theorem rowDarts_nil {V : Type*} (s : V) : rowDarts s [] = ∅ := by
  ext d
  simp [rowDarts]

/-- The union of the directed incidences in a list of named rows. -/
private def written {V : Type*} : List (NamedRow V) → Set (Dart V)
  | [] => ∅
  | (v, es) :: rs => rowDarts v es ∪ written rs

private theorem written_append {V : Type*} (rs ss : List (NamedRow V)) :
    written (rs ++ ss) = written rs ∪ written ss := by
  induction rs with
  | nil => simp [written]
  | cons a rs ih => simp [written, ih, Set.union_assoc]

private theorem written_mem {V : Type*} {rs : List (NamedRow V)} {v u : V} {p : Port} :
    (v, u, p) ∈ written rs ↔ ∃ es, (v, es) ∈ rs ∧ (u, p) ∈ es := by
  induction rs with
  | nil => simp [written]
  | cons a rs ih =>
    obtain ⟨z, a⟩ := a
    simp only [written, Set.mem_union, rowDarts, Set.mem_ofPred_eq, ih, List.mem_cons, Prod.mk.injEq]
    grind

/-- Every directed incidence in the set has a reverse incidence whose port links to its own. -/
private def Paired {V : Type*} (s : Set (Dart V)) : Prop :=
  ∀ v u p, (v, u, p) ∈ s → ∃ q, (u, v, q) ∈ s ∧ link p q

private theorem pair_edge {V : Type*} (u v : V) {p q : Port} (h : link p q) :
    Paired ({(u, v, p)} ∪ {(v, u, q)} : Set (Dart V)) := by
  rintro x y t (hxy | hyx)
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hxy) |>.imp_right Prod.mk.inj
    exact ⟨q, Or.inr rfl, h⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hyx) |>.imp_right Prod.mk.inj
    exact ⟨p, Or.inl rfl, h.1.symm, h.2.symm⟩

private theorem pair_union {V : Type*} {s t : Set (Dart V)} (hs : Paired s) (ht : Paired t) :
    Paired (s ∪ t) := by
  intro x y p h
  rcases h with hx | hx
  · obtain ⟨q, hq, hp⟩ := hs _ _ _ hx
    exact ⟨q, Or.inl hq, hp⟩
  · obtain ⟨q, hq, hp⟩ := ht _ _ _ hx
    exact ⟨q, Or.inr hq, hp⟩

/-- The set of directed incidences appearing in a given list. -/
private def listed {V : Type*} (ds : List (Dart V)) : Set (Dart V) := {d | d ∈ ds}

private theorem listed_append {V : Type*} (ds fs : List (Dart V)) :
    listed (ds ++ fs) = listed ds ∪ listed fs := by ext; simp [listed]

/-- The neighbour ports among the recorded exterior incidences starting at the restored centre. -/
private def markedEntries {V : Type*} [DecidableEq V] (w : V) (ds : List (Dart V)) :
    List (V × Port) := ds.filterMap fun d => if d.1 = w then some d.2 else none

/-- The interior and exterior vertex names of an inward-oriented incidence from a centre. -/
private def contactNames {V : Type*} (d : Dart V) := (d.2.1, d.1)

/-- A realization on named vertices giving all its local counts, exterior contact ports and linked
reverse incidences. -/
private structure Reading {V : Type*} [DecidableEq V] (t : Planted V) (w parent : V)
    (bs : List Port) (s : Option Port) where
  rows : List (NamedRow V)
  outside : List (Dart V)
  names : rows.map rowNames = t.rosters parent
  counts : ∀ e ∈ rows, counted (rowPorts e)
  contacts : outside.map contactNames = t.contacts parent
  marked : (markedEntries w outside).map Prod.snd = bs
  red : ∀ z u p, (z, u, p) ∈ outside → z ≠ w → p = ⟨2, 2⟩
  pairs : Paired (written rows ∪ listed outside ∪ rowDarts parent (slots t.first s))

private theorem slot_presence {V : Type*} [DecidableEq V] {w : V} {t : Planted V}
    {bs : List Port} {p s : Option Port} (h : (t.shape w).eval bs p) (hs : matched s p) :
    t.first.isSome = s.isSome := by
  cases t with
  | empty => obtain ⟨_, rfl⟩ := h; cases s <;> simp_all [matched, Planted.first]
  | outside z =>
    by_cases hz : z = w
    · simp only [Planted.shape, ite_eq_left hz, Branch.eval] at h
      obtain ⟨_, _, rfl⟩ := h
      cases s <;> simp_all [matched, Planted.first]
    · simp only [Planted.shape, ite_eq_right hz, Branch.eval] at h
      obtain ⟨_, rfl⟩ := h
      cases s <;> simp_all [matched, Planted.first]
  | point v l r => cases p <;> cases s <;> simp_all [Planted.shape, Branch.eval, matched, Planted.first]
  | triangle v a b l r => cases p <;> cases s <;> simp_all [Planted.shape, Branch.eval, matched, Planted.first]

private instance (ps : List Port) : Decidable (counted ps) := by
  unfold counted
  infer_instance

set_option maxRecDepth 15000 in
private theorem point_count : ∀ (p : Port) (x y : Option Port), nodePorts false p x y →
    counted (p :: (x.toList ++ y.toList)) := by decide

/-- The port on an internal triangle edge, computed from the other internal hue and optional
exterior port. -/
private def inPort (c d : Hue) (e : Option Port) := pin c (d :: (e.map Port.hue).toList)

private theorem cyclic_count : ∀ (l r : Hue) (e : Option Port),
    (∀ p, e = some p → p = pin p.hue [l, r]) →
    counted (e.toList ++ [inPort r l e, inPort l r e]) ∧
    counted (inPort l r e :: inPort r l e :: e.toList) ∧
    counted (inPort r l e :: inPort l r e :: e.toList) := by decide

private theorem combine_readings {V : Type*} [DecidableEq V] {w parent lp rp : V}
    {t l r : Planted V} {s x y : Option Port} {n : Nat} {bs : List Port}
    (L : Reading l w lp (bs.take n) x) (R : Reading r w rp (bs.drop n) y)
    (heads : List (NamedRow V)) (central : Set (Dart V)) (hp : Paired central)
    (hn : heads.map rowNames ++ (l.rosters lp ++ r.rosters rp) = t.rosters parent)
    (ht : l.contacts lp ++ r.contacts rp = t.contacts parent)
    (hcount : ∀ e ∈ heads, counted (rowPorts e))
    (hjoin : written heads ∪ rowDarts parent (slots t.first s) =
      central ∪ (rowDarts lp (slots l.first x) ∪ rowDarts rp (slots r.first y))) :
    Nonempty (Reading t w parent bs s) := by
  refine ⟨⟨heads ++ (L.rows ++ R.rows), L.outside ++ R.outside, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [List.map_append, L.names, R.names] using hn
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hcount e h
    · rcases List.mem_append.mp h with h | h
      · exact L.counts e h
      · exact R.counts e h
  · simpa only [List.map_append, L.contacts, R.contacts] using ht
  · have hm : markedEntries w (L.outside ++ R.outside) =
        markedEntries w L.outside ++ markedEntries w R.outside := by
      simp only [markedEntries, List.filterMap_append]
    rw [hm, List.map_append, L.marked, R.marked, List.take_append_drop]
  · intro z u p he hz
    exact (List.mem_append.mp he).elim (fun h => L.red z u p h hz) (fun h => R.red z u p h hz)
  · have eq : written (heads ++ (L.rows ++ R.rows)) ∪ listed (L.outside ++ R.outside) ∪
          rowDarts parent (slots t.first s) =
        central ∪ ((written L.rows ∪ listed L.outside ∪ rowDarts lp (slots l.first x)) ∪
          (written R.rows ∪ listed R.outside ∪ rowDarts rp (slots r.first y))) := by
      simp only [written_append, listed_append]
      calc
        _ = (written heads ∪ rowDarts parent (slots t.first s)) ∪
          ((written L.rows ∪ listed L.outside) ∪ (written R.rows ∪ listed R.outside)) := by ac_rfl
        _ = _ := by rw [hjoin]; ac_rfl
    rw [eq]
    exact pair_union hp (pair_union L.pairs R.pairs)

private theorem outside_reading {V : Type*} [DecidableEq V] (w z parent : V)
    (bs : List Port) (p s : Port) (hs : link s p)
    (hb : (if z = w then .mark else .red : Branch).eval bs (some p)) :
    Nonempty (Reading (.outside z) w parent bs (some s)) := by
  refine ⟨⟨[], [(z, parent, p)], rfl, by simp, rfl, ?_, ?_, ?_⟩⟩
  · by_cases hz : z = w
    · simp only [ite_eq_left hz, Branch.eval] at hb
      obtain ⟨a, rfl, h⟩ := hb
      obtain rfl := Option.some.inj h
      simp [markedEntries, hz]
    · simp only [ite_eq_right hz, Branch.eval] at hb
      simp [markedEntries, hz, hb.1]
  · intro v u q hmem hv
    have he : (v, u, q) = (z, parent, p) := List.mem_singleton.mp hmem
    cases he
    simp only [ite_eq_right hv, Branch.eval] at hb
    exact Option.some.inj hb.2
  · have he : listed [(z, parent, p)] = {(z, parent, p)} := by ext; simp [listed]
    simpa only [written, he, Set.empty_union, Planted.first, slots, rowDarts_cons, rowDarts_nil,
      Set.union_empty, Set.union_comm] using pair_edge parent z hs

private theorem point_reading {V : Type*} [DecidableEq V] {w parent v : V}
    {l r : Planted V} {s p : Port} {x y : Option Port} {n : Nat} {bs : List Port}
    (L : Reading l w v (bs.take n) x) (R : Reading r w v (bs.drop n) y)
    (hx : l.first.isSome = x.isSome) (hy : r.first.isSome = y.isSome)
    (hs : link s p) (hn : nodePorts false p x y) :
    Nonempty (Reading (.point v l r) w parent bs (some s)) := by
  let es := (parent, p) :: (slots l.first x ++ slots r.first y)
  apply combine_readings L R [(v, es)] _ (pair_edge parent v hs)
  · simp [es, rowNames, slots_names hx, slots_names hy, Planted.rosters]
  · rfl
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    simpa [rowPorts, es, slots_ports hx, slots_ports hy] using point_count p x y hn
  · simp only [es, written, Planted.first, slots, rowDarts_cons, rowDarts_append, rowDarts_nil,
      Set.union_empty]
    ac_rfl

private theorem triangle_reading {V : Type*} [DecidableEq V] {w parent v a b : V}
    {l r : Planted V} {s p : Port} {x y : Option Port} {n : Nat} {bs : List Port}
    (L : Reading l w a (bs.take n) x) (R : Reading r w b (bs.drop n) y)
    (hx : l.first.isSome = x.isSome) (hy : r.first.isSome = y.isSome)
    (hs : link s p) (hn : nodePorts true p x y) :
    Nonempty (Reading (.triangle v a b l r) w parent bs (some s)) := by
  obtain ⟨c, hrow, hedge⟩ := hn
  let z : Fin 3 → Option Port := ![some p, x, y]
  let left (i : Fin 3) := inPort (c (i - 1)) (c i) (z i)
  let right (i : Fin 3) := inPort (c i) (c (i - 1)) (z i)
  have h01 : link (right 0) (left 1) := ⟨rfl, hedge 0⟩
  have h12 : link (right 1) (left 2) := ⟨rfl, hedge 1⟩
  have h20 : link (right 2) (left 0) := ⟨rfl, hedge 2⟩
  let ev : List (V × Port) := [(parent, p), (a, right 0), (b, left 0)]
  let ea := (v, left 1) :: (b, right 1) :: slots l.first x
  let eb := (v, right 2) :: (a, left 2) :: slots r.first y
  apply combine_readings L R [(v, ev), (a, ea), (b, eb)] _
    (pair_union (pair_edge parent v hs) (pair_union (pair_edge v a h01)
      (pair_union (pair_edge a b h12) (pair_edge b v h20))))
  · simp [ev, ea, eb, rowNames, slots_names hx, slots_names hy, Planted.rosters]
  · rfl
  · have hp0 := (cyclic_count (c 2) (c 0) (some p) (hrow 0)).1
    have hp1 := (cyclic_count (c 0) (c 1) x (hrow 1)).2.1
    have hp2 := (cyclic_count (c 1) (c 2) y (hrow 2)).2.2
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hp0
    · change counted ([(left 1), (right 1)] ++ (slots l.first x).map Prod.snd)
      rw [slots_ports hx]
      exact hp1
    · change counted ([(right 2), (left 2)] ++ (slots r.first y).map Prod.snd)
      rw [slots_ports hy]
      exact hp2
  · simp only [written, ev, ea, eb, Planted.first, slots, rowDarts_cons, rowDarts_nil, Set.union_empty]
    ac_rfl

private theorem read_branch {V : Type*} [DecidableEq V] (t : Planted V) (w parent : V)
    (bs : List Port) (s o : Option Port) (he : (t.shape w).eval bs o) (hs : matched s o) :
    Nonempty (Reading t w parent bs s) := by
  induction t generalizing parent bs s o with
  | empty =>
    obtain ⟨rfl, rfl⟩ := he
    cases s with
    | some s => exact hs.elim
    | none =>
      refine ⟨⟨[], [], rfl, by simp, rfl, rfl, by simp, ?_⟩⟩
      intro v u p h
      simp [written, listed, Planted.first, slots, rowDarts] at h
  | outside z =>
    have hpr := slot_presence he hs
    cases s with
    | none => contradiction
    | some s =>
      cases o with
      | none => exact hs.elim
      | some p => exact outside_reading w z parent bs p s hs he
  | point v l r il ir =>
    cases o with
    | none => exact he.elim
    | some p =>
      cases s with
      | none => exact hs.elim
      | some s =>
        obtain ⟨x, y, u, q, hn, hx, hy, hel, her⟩ := he
        obtain ⟨L⟩ := il v _ x u hel hx
        obtain ⟨R⟩ := ir v _ y q her hy
        exact point_reading L R (slot_presence hel hx) (slot_presence her hy) hs hn
  | triangle v a b l r il ir =>
    cases o with
    | none => exact he.elim
    | some p =>
      cases s with
      | none => exact hs.elim
      | some s =>
        obtain ⟨x, y, u, q, hn, hx, hy, hel, her⟩ := he
        obtain ⟨L⟩ := il a _ x u hel hx
        obtain ⟨R⟩ := ir b _ y q her hy
        exact triangle_reading L R (slot_presence hel hx) (slot_presence her hy) hs hn

private theorem row_from_list {V : Type*} {G : SimpleGraph V} {u : V}
    (es : List (V × Port)) (hn : (es.map Prod.fst).Nodup)
    (he : ∀ v, G.Adj u v ↔ v ∈ es.map Prod.fst) (hp : counted (es.map Prod.snd)) :
    ∃ row : StarRow G u, ∀ v p, (v, p) ∈ es → row.get v = p := by
  classical
  let vertex (i : Fin es.length) := (es.get i).1
  let state (i : Fin es.length) := (es.get i).2
  have vlist : List.ofFn vertex = es.map Prod.fst := List.ofFn_getElem_eq_map es _
  have plist : List.ofFn state = es.map Prod.snd := List.ofFn_getElem_eq_map es _
  let emb : Fin es.length ↪ V := ⟨vertex, List.nodup_ofFn.mp (vlist.symm ▸ hn)⟩
  have nb (v : V) : G.Adj u v ↔ v ∈ Set.range emb := by
    rw [he, ← vlist, List.mem_ofFn]
    rfl
  obtain ⟨row, hrow⟩ := star_row_of_ports emb nb state (by
    intro i
    have hi : state i ∈ es.map Prod.snd := plist ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
    have hc := hp _ hi
    rw [← plist, List.map_ofFn, List.count_ofFn] at hc
    have hs : {j | (state j).hue = (state i).hue} =
        (↑(Finset.univ.filter fun j => (state j).hue = (state i).hue) : Set (Fin es.length)) := by
      ext j
      simp
    rw [hs, Set.ncard_coe_finset]
    exact hc)
  refine ⟨row, fun v p h => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  have ev : emb i = v := congrArg Prod.fst hi
  have ep : state i = p := congrArg Prod.snd hi
  rw [← ev, ← ep]
  exact hrow i

private theorem unique_entry {V P : Type*} {xs : List (V × P)}
    (hn : (xs.map Prod.fst).Nodup) {v : V} {a b : P}
    (ha : (v, a) ∈ xs) (hb : (v, b) ∈ xs) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons e xs ih =>
    obtain ⟨z, q⟩ := e
    obtain ⟨hnew, ht⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rcases List.mem_cons.mp hb with h | h
      · exact (Prod.mk.inj h).2.symm
      · exact (hnew (List.mem_map.mpr ⟨_, h, rfl⟩)).elim
    · rcases List.mem_cons.mp hb with h' | h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact (hnew (List.mem_map.mpr ⟨_, h, rfl⟩)).elim
      · exact ih ht h h'

private theorem marked_mem {V : Type*} [DecidableEq V] (w u : V) (p : Port) (ds : List (Dart V)) :
    (u, p) ∈ markedEntries w ds ↔ (w, u, p) ∈ ds := by
  induction ds with
  | nil => simp [markedEntries]
  | cons d ds ih =>
    obtain ⟨z, v, q⟩ := d
    by_cases hz : z = w
    · subst z
      simp [markedEntries, Prod.mk.injEq]
    · simp [markedEntries, hz, Ne.symm hz]

/-- Install the centre and triangle colours and all parent/child incidences
from a realization of the two marked branches. -/
theorem separableWith_of_centre_layout {n : ℕ} {G : SimpleGraph (Fin n)}
    {I : Set (Fin n)} (hc : CactusComplement G I) {w : Fin n} (hw : w ∈ I)
    (layout : CentreLayout G I w) (a : Fin 3 → Ports.Port) (p : Ports.Port)
    (ha : Ports.star a) (hp : Ports.link (a 0) p)
    (he : (Ports.Branch.node false (layout.left.shape w) (layout.right.shape w)).eval
      [a 1, a 2] (some p)) : SeparableWith G 3 := by
  classical
  let t := Planted.point layout.root layout.left layout.right
  obtain ⟨R⟩ := read_branch t w w [a 1, a 2] (some (a 0)) (some p) he hp
  let os : List (Dart (Fin n)) := (w, layout.root, a 0) :: R.outside
  let D := written R.rows ∪ listed os
  have ds : Paired D := by
    have hos : listed os = {(w, layout.root, a 0)} ∪ listed R.outside := by
      ext d
      simp [listed, os]
    change Paired (written R.rows ∪ listed os)
    rw [hos]
    simpa only [t, Planted.first, slots, rowDarts_cons, rowDarts_nil, Set.union_empty,
      Set.empty_union, Set.union_assoc, Set.union_left_comm, Set.union_comm] using R.pairs
  have keys : R.rows.map Prod.fst = (t.rosters w).map Prod.fst := by
    rw [← R.names, List.map_map]
    rfl
  have hkeys : (R.rows.map Prod.fst).Nodup := keys ▸ layout.once
  have belongs (z : Fin n) : z ∈ R.rows.map Prod.fst ↔ z ∉ I := keys ▸ layout.covers z
  have row_spec {z : Fin n} {es : List (Fin n × Port)} (hr : (z, es) ∈ R.rows) :
      (es.map Prod.fst).Nodup ∧ ∀ u, G.Adj z u ↔ u ∈ es.map Prod.fst := by
    apply layout.stars
    rw [← R.names]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  have inside_row {z : Fin n} (hz : z ∉ I) : ∃ es, (z, es) ∈ R.rows := by
    obtain ⟨⟨_, es⟩, h, rfl⟩ := List.mem_map.mp ((belongs z).mpr hz)
    exact ⟨es, h⟩
  have os_out {z u : Fin n} {q : Port} (ho : (z, u, q) ∈ os) : z ∈ I := by
    rcases List.mem_cons.mp ho with heq | hm
    · simpa only [(Prod.mk.inj heq).1] using hw
    · apply layout.external u z
      rw [← R.contacts]
      exact List.mem_map.mpr ⟨_, hm, rfl⟩
  have external_only {z u : Fin n} {q : Port} (hz : z ∈ I) (h : (z, u, q) ∈ D) :
      (z, u, q) ∈ os := by
    rcases h with h | h
    · obtain ⟨es, he, _⟩ := written_mem.mp h
      exact ((belongs z).mp (List.mem_map.mpr ⟨_, he, rfl⟩) hz).elim
    · exact h
  have inner_dart {u v : Fin n} (hu : u ∉ I) (huv : G.Adj u v) : ∃ q, (u, v, q) ∈ D := by
    obtain ⟨es, hr⟩ := inside_row hu
    obtain ⟨⟨_, q⟩, hm, rfl⟩ := List.mem_map.mp (((row_spec hr).2 v).mp huv)
    exact ⟨q, Or.inl (written_mem.mpr ⟨es, hr, hm⟩)⟩
  have exists_dart {u v : Fin n} (huv : G.Adj u v) : ∃ q, (u, v, q) ∈ D := by
    by_cases hu : u ∈ I
    · have hv : v ∉ I := fun hv => hc.independent hu hv huv
      obtain ⟨q, hq⟩ := inner_dart hv huv.symm
      obtain ⟨q', hq', _⟩ := ds v u q hq
      exact ⟨q', hq'⟩
    · exact inner_dart hu huv
  let es := markedEntries w os
  have colours : es.map Prod.snd = [a 0, a 1, a 2] := by
    simpa [es, os, markedEntries] using congrArg (List.cons (a 0)) R.marked
  have size : (es.map Prod.fst).length = 3 := by
    simpa using congrArg List.length colours
  let S := (es.map Prod.fst).toFinset
  have sub : G.neighborSet w ⊆ (S : Set (Fin n)) := by
    intro v hv
    obtain ⟨q, hq⟩ := exists_dart (show G.Adj w v from hv)
    have hm := (marked_mem w v q os).mpr (external_only hw hq)
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩))
  have hn := hc.cubic hw
  have hsmall : S.card ≤ (es.map Prod.fst).length := List.toFinset_card_le _
  have hlarge := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at hlarge
  have hlen : S.card = (es.map Prod.fst).length := by omega
  have nodup : (es.map Prod.fst).Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := (⟦es.map Prod.fst⟧ : Multiset (Fin n)))).mp hlen
  have same : G.neighborSet w = (S : Set (Fin n)) := Set.eq_of_subset_of_ncard_le sub
    (by rw [Set.ncard_coe_finset]; omega)
  have on_w (v : Fin n) : G.Adj w v ↔ v ∈ es.map Prod.fst := by
    change v ∈ G.neighborSet w ↔ _
    rw [same]
    exact List.mem_toFinset
  have wn : nodePorts false (a 0) (some (a 1)) (some (a 2)) := by
    refine ⟨ha 0, ?_, ?_⟩
    · rintro q heq
      obtain rfl := Option.some.inj heq
      exact (ha 1).trans ((by decide : ∀ (x y z : Hue), pin x [y,z] = pin x [z,y]) _ _ _)
    · rintro q heq
      obtain rfl := Option.some.inj heq
      exact ha 2
  have wc : counted (es.map Prod.snd) := colours ▸ point_count _ _ _ wn
  obtain ⟨wrow, hwrow⟩ := row_from_list es nodup on_w wc
  have rows (z : Fin n) : ∃ row : StarRow G z, ∀ v q, (z, v, q) ∈ D → row.get v = q := by
    by_cases hz : z ∈ I
    · by_cases hzw : z = w
      · subst z
        exact ⟨wrow, fun v q h => hwrow v q ((marked_mem w v q os).mpr (external_only hw h))⟩
      · let row : StarRow G z :=
          ⟨fun _ => ⟨2, 2⟩, fun _ _ => by
            change 3 = {v | G.Adj z v ∧ (2 : Hue) = 2}.ncard
            have eq : {v | G.Adj z v ∧ (2 : Hue) = 2} = G.neighborSet z := by ext; simp
            rw [eq]
            exact (hc.cubic hz).symm⟩
        refine ⟨row, fun v q hq => ?_⟩
        have oh := external_only hz hq
        rcases List.mem_cons.mp oh with hh | hh
        · exact (hzw (Prod.mk.inj hh).1).elim
        · exact (R.red z v q hh hzw).symm
    · obtain ⟨xs, hxs⟩ := inside_row hz
      obtain ⟨hnd, hadj⟩ := row_spec hxs
      obtain ⟨row, hrow⟩ := row_from_list xs hnd hadj (R.counts _ hxs)
      refine ⟨row, fun v q h => ?_⟩
      rcases h with h | h
      · obtain ⟨ys, hys, hq⟩ := written_mem.mp h
        obtain rfl := unique_entry hkeys hxs hys
        exact hrow _ _ hq
      · exact (hz (os_out h)).elim
  choose row hrow using rows
  apply separableWith_of_star_rows row
  intro u v huv
  obtain ⟨q, hq⟩ := exists_dart huv
  obtain ⟨s, hs, hlink⟩ := ds u v q hq
  rwa [hrow u v q hq, hrow v u s hs]

end SubcubicLocallyIrregular
