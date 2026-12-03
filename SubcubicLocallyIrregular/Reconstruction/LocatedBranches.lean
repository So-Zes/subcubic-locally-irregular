import SubcubicLocallyIrregular.Ports.RosterMarks
import SubcubicLocallyIrregular.Decomposition.CactusCases
import SubcubicLocallyIrregular.Decomposition.RootTree
import SubcubicLocallyIrregular.Reconstruction.PhysicalFrame

/-!
# Locating the two marked branches

Root the tree of points and red-free triangles at a neighbour of a restored centre. Expand its
frames into lists of original neighbours, so the other two centre edges appear as the two marks.
See Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A rooted list of all stars outside the centres, with two marks for the restored centre and
complete, duplicate-free neighbour lists. -/
structure CentreLayout {V : Type*} [DecidableEq V] (G : SimpleGraph V) (I : Set V) (w : V) where
  root : V
  left : Planted V
  right : Planted V
  once : (((Planted.point root left right).rosters w).map Prod.fst).Nodup
  covers : ∀ v, v ∈ ((Planted.point root left right).rosters w).map Prod.fst ↔ v ∉ I
  stars : ∀ v ns, (v, ns) ∈ (Planted.point root left right).rosters w →
    ns.Nodup ∧ ∀ u, G.Adj v u ↔ u ∈ ns
  external : ∀ v z, (v, z) ∈ (Planted.point root left right).contacts w → z ∈ I
  regular : (Ports.Branch.node false (left.shape w) (right.shape w)).regular
  marked : (left.shape w).marks + (right.shape w).marks = 2
  left_root : left.shape w ≠ .mark
  right_root : right.shape w ≠ .mark

/-- One outgoing slot of a bag, either unused, ending at an exterior vertex, or continuing into a
child bag. -/
private inductive LayoutSlot (V B : Type*) where
  | empty
  | outside (v : V)
  | child (b : B)

/-- The child bag named by an outgoing slot, if it has one. -/
private def LayoutSlot.childBag {V B : Type*} : LayoutSlot V B → Option B
  | .child b => some b
  | _ => none

/-- The original vertex at the other end of an outgoing edge, if the edge is present. -/
private def LayoutSlot.label {V B : Type*} (entry : B → V) : LayoutSlot V B → Option V
  | .empty => none
  | .outside v => some v
  | .child b => some (entry b)

/-- Expand a child slot by its subtree, retaining empty slots and exterior contacts. -/
private def LayoutSlot.fill {V B : Type*} (t : B → Planted V) : LayoutSlot V B → Planted V
  | .empty => .empty
  | .outside v => .outside v
  | .child b => t b

/-- The entry vertex, optional other triangle vertices and two outgoing slots of a rooted bag. -/
private structure LayoutFrame (V B : Type*) where
  entry : V
  triangle : Option (V × V)
  left : LayoutSlot V B
  right : LayoutSlot V B

/-- Join each outgoing slot to its subtree to form the planted point or triangle. -/
private def LayoutFrame.build {V B : Type*} (f : LayoutFrame V B) (t : B → Planted V) : Planted V :=
  match f.triangle with
  | none => .point f.entry (f.left.fill t) (f.right.fill t)
  | some (a, b) => .triangle f.entry a b (f.left.fill t) (f.right.fill t)

/-- The child bags of a frame in left-to-right order. -/
private def LayoutFrame.children {V B : Type*} (f : LayoutFrame V B) : List B :=
  f.left.childBag.toList ++ f.right.childBag.toList

/-- The vertex at which a left child is attached in the parent bag. -/
private def LayoutFrame.leftParent {V B : Type*} (f : LayoutFrame V B) : V :=
  (f.triangle.map Prod.fst).getD f.entry

/-- The vertex at which a right child is attached in the parent bag. -/
private def LayoutFrame.rightParent {V B : Type*} (f : LayoutFrame V B) : V :=
  (f.triangle.map Prod.snd).getD f.entry

/-- List each vertex of the frame with its original neighbours, using the entry names of its child
bags. -/
private def LayoutFrame.rows {V B : Type*} (f : LayoutFrame V B) (entry : B → V) (p : V) :
    List (V × List V) :=
  match f.triangle with
  | none => [(f.entry, p :: ((f.left.label entry).toList ++ (f.right.label entry).toList))]
  | some (a, b) => [(f.entry, [p, a, b]), (a, f.entry :: b :: (f.left.label entry).toList),
      (b, f.entry :: a :: (f.right.label entry).toList)]

private theorem LayoutSlot.first_fill {V B : Type*} (s : LayoutSlot V B) {entry : B → V}
    {t : B → Planted V} (h : ∀ b, (t b).first = some (entry b)) :
    (s.fill t).first = s.label entry := by
  cases s with
  | empty | outside => rfl
  | child b => exact h b

private theorem LayoutFrame.rows_build {V B : Type*} (f : LayoutFrame V B) {t : B → Planted V}
    {entry before : B → V} (p : V) (h : ∀ b, (t b).first = some (entry b))
    (hl : ∀ c, f.left.childBag = some c → before c = f.leftParent)
    (hr : ∀ c, f.right.childBag = some c → before c = f.rightParent) :
    (f.build t).rosters p = f.rows entry p ++ f.children.flatMap (fun c => (t c).rosters (before c)) := by
  have slot (s : LayoutSlot V B) (v : V) (hv : ∀ c, s.childBag = some c → before c = v) :
      (s.fill t).rosters v = s.childBag.toList.flatMap (fun c => (t c).rosters (before c)) := by
    cases s with
    | empty | outside => rfl
    | child c => simp [LayoutSlot.fill, LayoutSlot.childBag, hv c rfl]
  have h₁ := slot f.left _ hl
  have h₂ := slot f.right _ hr
  cases ht : f.triangle with
  | none =>
    simpa [LayoutFrame.build, LayoutFrame.rows, LayoutFrame.children, ht, Planted.rosters,
      LayoutSlot.first_fill _ h, LayoutFrame.leftParent, LayoutFrame.rightParent] using
      congrArg₂ (fun a b => (f.entry, p :: ((f.left.label entry).toList ++
        (f.right.label entry).toList)) :: (a ++ b)) h₁ h₂
  | some pair =>
    obtain ⟨a, b⟩ := pair
    simpa [LayoutFrame.build, LayoutFrame.rows, LayoutFrame.children, ht, Planted.rosters,
      LayoutSlot.first_fill _ h, LayoutFrame.leftParent, LayoutFrame.rightParent] using
      congrArg₂ (fun s t => (f.entry, [p, a, b]) :: (a, f.entry :: b :: (f.left.label entry).toList) ::
        (b, f.entry :: a :: (f.right.label entry).toList) :: (s ++ t)) h₁ h₂

private theorem parent_sum {B M : Type*} [Fintype B] [DecidableEq B] [AddCancelCommMonoid M]
    (r : B) (parent : B → B) (total own : B → M) (children : B → List B)
    (hn : ∀ b, (children b).Nodup)
    (hc : ∀ b c, c ∈ children b ↔ c ≠ r ∧ parent c = b)
    (h : ∀ b, total b = own b + ((children b).map total).sum) : total r = ∑ b, own b := by
  classical
  let S := Finset.univ.erase r
  have hset (b : B) : (children b).toFinset = S.filter (fun c => parent c = b) := by
    ext c
    simp [S, hc]
  have heq : (∑ b, total b) = (∑ b, own b) + ∑ c ∈ S, total c := by
    calc
      _ = ∑ b, (own b + ((children b).map total).sum) := Finset.sum_congr rfl fun b _ => h b
      _ = _ := by
        simp_rw [← List.sum_toFinset total (hn _), hset]
        rw [Finset.sum_add_distrib, Finset.sum_fiberwise]
  rw [← Finset.add_sum_erase Finset.univ total (Finset.mem_univ r)] at heq
  exact add_right_cancel heq

private theorem LayoutFrame.build_congr {V B : Type*} (f : LayoutFrame V B) {a b : B → Planted V}
    (h : ∀ c ∈ f.children, a c = b c) : f.build a = f.build b := by
  have same (s : LayoutSlot V B) (hs : ∀ c ∈ s.childBag.toList, c ∈ f.children) :
      s.fill a = s.fill b := by
    cases s with
    | empty | outside => rfl
    | child c => exact h c (hs c (by simp [LayoutSlot.childBag]))
  have hl := same f.left (fun c hc => List.mem_append_left _ hc)
  have hr := same f.right (fun c hc => List.mem_append_right _ hc)
  cases ht : f.triangle <;> simp [LayoutFrame.build, ht, hl, hr]

/-- Expand the bag tree to the specified depth, starting with empty branches. -/
private def frameStage {V B : Type*} (frame : B → LayoutFrame V B) : ℕ → B → Planted V
  | 0, _ => .empty
  | i + 1, b => (frame b).build (frameStage frame i)

private theorem exists_frame_trees {V B : Type*} [Fintype B] (frame : B → LayoutFrame V B)
    (depth : B → ℕ) (hd : ∀ b c, c ∈ (frame b).children → depth c = depth b + 1) :
    ∃ t : B → Planted V, ∀ b, t b = (frame b).build t := by
  classical
  let maxDepth := Finset.univ.sup depth
  have leMax (b : B) : depth b ≤ maxDepth := Finset.le_sup (Finset.mem_univ b)
  let t (b : B) := frameStage frame (maxDepth + 1 - depth b) b
  refine ⟨t, fun b => ?_⟩
  have h := leMax b
  change frameStage frame (maxDepth + 1 - depth b) b = (frame b).build t
  rw [show maxDepth + 1 - depth b = (maxDepth - depth b) + 1 by omega]
  rw [frameStage]
  apply LayoutFrame.build_congr
  intro c hc
  have := hd b c hc
  change frameStage frame (maxDepth - depth b) c = frameStage frame (maxDepth + 1 - depth c) c
  congr 1
  omega

private theorem frame_induction {B : Type*} [Fintype B] (depth : B → ℕ) (child : B → B → Prop)
    (hd : ∀ b c, child b c → depth c = depth b + 1) (P : B → Prop)
    (step : ∀ b, (∀ c, child b c → P c) → P b) (b : B) : P b := by
  classical
  let maxDepth := Finset.univ.sup depth
  have leMax (c : B) : depth c ≤ maxDepth := Finset.le_sup (Finset.mem_univ c)
  induction e : maxDepth - depth b using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    apply step
    intro c hc
    apply ih (maxDepth - depth c) _ c rfl
    have := hd b c hc
    have := leMax c
    omega

private theorem parent_lists {B X : Type*} [Fintype B] [DecidableEq B] (r : B) (parent : B → B)
    (whole own : B → List X) (children : B → List B) (hn : ∀ b, (children b).Nodup)
    (hc : ∀ b c, c ∈ children b ↔ c ≠ r ∧ parent c = b)
    (h : ∀ b, whole b = own b ++ (children b).flatMap whole) :
    (↑(whole r) : Multiset X) = ∑ b, (↑(own b) : Multiset X) := by
  have flat (cs : List B) : (↑(cs.flatMap whole) : Multiset X) =
      (cs.map fun c => (↑(whole c) : Multiset X)).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [← Multiset.coe_add, ih]
  apply parent_sum r parent (fun b => (↑(whole b) : Multiset X)) _ children hn hc
  intro b
  rw [h b]
  rw [← Multiset.coe_add, flat]

/-- A finite system of bag frames with their root, parents, depths, entry edges and ownership of
vertices. -/
private structure LayoutPlan {V : Type*} (G : SimpleGraph V) (I : Set V) (w : V) (B : Type*) where
  root : B
  parent : B → B
  depth : B → ℕ
  frame : B → LayoutFrame V B
  before : B → V
  home : V → Option B
  before_root : before root = w
  root_point : (frame root).triangle = none
  unique_children : ∀ b, (frame b).children.Nodup
  all_children : ∀ b c, c ∈ (frame b).children ↔ c ≠ root ∧ parent c = b
  below : ∀ b c, c ∈ (frame b).children → depth c = depth b + 1
  from_left : ∀ b c, (frame b).left.childBag = some c → before c = (frame b).leftParent
  from_right : ∀ b c, (frame b).right.childBag = some c → before c = (frame b).rightParent
  home_outside : ∀ v, home v = none ↔ v ∈ I
  names : ∀ b, let names := ((frame b).rows (fun c => (frame c).entry) (before b)).map Prod.fst
    names.Nodup ∧ ∀ v, v ∈ names ↔ home v = some b
  stars : ∀ b v ns, (v, ns) ∈ (frame b).rows (fun c => (frame c).entry) (before b) →
    ns.Nodup ∧ ∀ z, G.Adj v z ↔ z ∈ ns
  outside : ∀ b z, (frame b).left = .outside z ∨ (frame b).right = .outside z → z ∈ I
  single_mark : ∀ b, ¬((frame b).left = .outside w ∧ (frame b).right = .outside w)
  triangle_inside : ∀ b, (frame b).triangle.isSome → ∀ z,
    (frame b).left ≠ .outside z ∧ (frame b).right ≠ .outside z

private theorem LayoutPlan.rosters {V B : Type*} [Fintype B] [DecidableEq B] [DecidableEq V]
    {G : SimpleGraph V} {I : Set V} {w : V} (d : LayoutPlan G I w B)
    {t : B → Planted V} (ht : ∀ b, t b = (d.frame b).build t) :
    let rows := (t d.root).rosters (d.before d.root)
    (rows.map Prod.fst).Nodup ∧ (∀ v, v ∈ rows.map Prod.fst ↔ v ∉ I) ∧
      ∀ v ns, (v, ns) ∈ rows → ns.Nodup ∧ ∀ z, G.Adj v z ↔ z ∈ ns := by
  classical
  let whole (b : B) := (t b).rosters (d.before b)
  let own (b : B) := (d.frame b).rows (fun c => (d.frame c).entry) (d.before b)
  let children (b : B) := (d.frame b).children
  have hfirst (b : B) : (t b).first = some (d.frame b).entry := by
    rw [ht b]
    cases h : (d.frame b).triangle <;> simp [LayoutFrame.build, h, Planted.first]
  have heq (b : B) : whole b = own b ++ (children b).flatMap whole := by
    change (t b).rosters _ = _
    rw [ht b]
    exact (d.frame b).rows_build _ hfirst (d.from_left b) (d.from_right b)
  have rows_eq := parent_lists d.root d.parent whole own children d.unique_children d.all_children heq
  have names_eq := parent_lists d.root d.parent (fun b => (whole b).map Prod.fst)
    (fun b => (own b).map Prod.fst) children d.unique_children d.all_children (fun b => by
      rw [heq b, List.map_append, List.map_flatMap])
  have counts (v : V) : ((whole d.root).map Prod.fst).count v = if v ∈ I then 0 else 1 := by
    have hcount (b : B) : ((own b).map Prod.fst).count v = if d.home v = some b then 1 else 0 := by
      by_cases hb : d.home v = some b
      · rw [ite_eq_left hb]
        exact List.count_eq_one_of_mem (d.names b).1 ((d.names b).2 v |>.mpr hb)
      · rw [ite_eq_right hb, List.count_eq_zero]
        exact fun h => hb ((d.names b).2 v |>.mp h)
    have hsum := congrArg (Multiset.count v) names_eq
    simp only [Multiset.coe_count, Multiset.count_sum', hcount] at hsum
    cases hh : d.home v with
    | none => simpa [hh, (d.home_outside v).mp hh] using hsum
    | some b =>
      have hv : v ∉ I := fun hi => by simpa [hh] using (d.home_outside v).mpr hi
      simpa [hh, hv] using hsum
  refine ⟨List.nodup_iff_count_le_one.mpr (fun v => ?_), ?_, ?_⟩
  · rw [counts]
    split <;> omega
  · intro v
    change v ∈ (whole d.root).map Prod.fst ↔ v ∉ I
    rw [← List.count_pos_iff, counts]
    split <;> simp_all
  · intro v ns hrow
    have hmult : (v, ns) ∈ (↑(whole d.root) : Multiset _) := hrow
    rw [rows_eq, Multiset.mem_sum] at hmult
    obtain ⟨b, _, hb⟩ := hmult
    exact d.stars b v ns hb

private theorem LayoutPlan.branches {V B : Type*} [Fintype B] [DecidableEq V]
    {G : SimpleGraph V} {I : Set V} {w : V} (d : LayoutPlan G I w B)
    {t : B → Planted V} (ht : ∀ b, t b = (d.frame b).build t) (b : B) :
    ((t b).shape w).regular ∧ ∀ v z, (v, z) ∈ (t b).contacts (d.before b) → z ∈ I := by
  have kind (c : B) : (t c).shape w ≠ .mark ∧ (t c).shape w ≠ .red := by
    rw [ht c]
    cases h : (d.frame c).triangle <;> simp [LayoutFrame.build, h, Planted.shape]
  have mark (s : LayoutSlot V B) : (s.fill t).shape w = .mark → s = .outside w := by
    cases s with
    | empty => simp [LayoutSlot.fill, Planted.shape]
    | outside v => by_cases h : v = w <;> simp [LayoutSlot.fill, Planted.shape, h]
    | child c => exact fun h => ((kind c).1 h).elim
  have red (s : LayoutSlot V B) : (s.fill t).shape w = .red → ∃ v, s = .outside v := by
    cases s with
    | empty => simp [LayoutSlot.fill, Planted.shape]
    | outside v => exact fun _ => ⟨v, rfl⟩
    | child c => exact fun h => ((kind c).2 h).elim
  apply frame_induction d.depth (fun a c => c ∈ (d.frame a).children) d.below _ _ b
  intro a ih
  have slot (s : LayoutSlot V B) (v : V)
      (includeChild : ∀ c, s.childBag = some c → c ∈ (d.frame a).children)
      (fromParent : ∀ c, s.childBag = some c → d.before c = v)
      (outside : ∀ z, s = .outside z → z ∈ I) :
      ((s.fill t).shape w).regular ∧ ∀ x z, (x, z) ∈ (s.fill t).contacts v → z ∈ I := by
    cases s with
    | empty => simp [LayoutSlot.fill, Planted.shape, Planted.contacts, Ports.Branch.regular]
    | outside z =>
      constructor
      · by_cases hz : z = w <;> simp [LayoutSlot.fill, Planted.shape, hz, Ports.Branch.regular]
      · rintro x y (h : (x, y) ∈ [(v, z)])
        obtain rfl : y = z := congrArg Prod.snd (List.mem_singleton.mp h)
        exact outside _ rfl
    | child c =>
      rw [← fromParent c rfl]
      exact ih c (includeChild c rfl)
  have hl := slot (d.frame a).left _ (fun c h => List.mem_append_left _ (by simp [h]))
    (d.from_left a) (fun z h => d.outside a z (Or.inl h))
  have hr := slot (d.frame a).right _ (fun c h => List.mem_append_right _ (by simp [h]))
    (d.from_right a) (fun z h => d.outside a z (Or.inr h))
  have hmarks := fun (hm : ((d.frame a).left.fill t).shape w = .mark ∧
        ((d.frame a).right.fill t).shape w = .mark) => d.single_mark a ⟨mark _ hm.1, mark _ hm.2⟩
  rw [ht a]
  cases htri : (d.frame a).triangle with
  | none =>
    simp only [LayoutFrame.build, htri, Planted.shape, Ports.Branch.regular, Bool.false_eq_true,
      false_implies, and_true, Planted.contacts, List.mem_append]
    simp only [LayoutFrame.leftParent, LayoutFrame.rightParent, htri, Option.map_none,
      Option.getD_none] at hl hr
    exact ⟨⟨hl.1, hr.1, hmarks⟩, fun v z h => h.elim (hl.2 v z) (hr.2 v z)⟩
  | some pair =>
    obtain ⟨a₁, a₂⟩ := pair
    have hn := d.triangle_inside a (by simp [htri])
    simp only [LayoutFrame.build, htri, Planted.shape, Ports.Branch.regular, true_implies,
      Planted.contacts, List.mem_append]
    simp only [LayoutFrame.leftParent, LayoutFrame.rightParent, htri, Option.map_some,
      Option.getD_some] at hl hr
    refine ⟨⟨hl.1, hr.1, hmarks, ?_, ?_, ?_, ?_⟩, fun v z h => h.elim (hl.2 v z) (hr.2 v z)⟩
    · exact fun h => (hn w).1 (mark _ h)
    · exact fun h => (hn w).2 (mark _ h)
    · intro h
      obtain ⟨z, hz⟩ := red _ h
      exact (hn z).1 hz
    · intro h
      obtain ⟨z, hz⟩ := red _ h
      exact (hn z).2 hz

private theorem LayoutPlan.layout {V B : Type*} [Finite V] [DecidableEq V] [Fintype B]
    [DecidableEq B] {G : SimpleGraph V} {I : Set V} {w : V} (d : LayoutPlan G I w B)
    (hw : w ∈ I) (hw3 : (G.neighborSet w).ncard = 3) (hi : ∀ x, G.Adj w x → x ∉ I) :
    Nonempty (CentreLayout G I w) := by
  obtain ⟨t, ht⟩ := exists_frame_trees d.frame d.depth d.below
  have ht0 : t d.root = .point (d.frame d.root).entry ((d.frame d.root).left.fill t)
      ((d.frame d.root).right.fill t) := by rw [ht d.root, LayoutFrame.build, d.root_point]
  obtain ⟨once, covers, stars⟩ := d.rosters ht
  obtain ⟨regular, external⟩ := d.branches ht d.root
  rw [ht0, d.before_root] at once covers stars external
  rw [ht0] at regular
  obtain ⟨hm, hl, hr⟩ := marks_of_complete_rosters G I w _ _ _ hw hw3 hi once covers stars
  exact ⟨⟨_, _, _, once, covers, stars, external, regular, hm, hl, hr⟩⟩

/-- The rooted tree and the ordered incoming edge of every bag, starting with an edge from the
chosen centre. -/
private structure BridgeEntries {V : Type*} (G : SimpleGraph V) (I : Set V) (w : V) where
  root : CactusBag G I
  parents : TreeParents (bridgeTree (InsideGraph G I)) root
  site : ∀ b : CactusBag G I, b.supp
  before : CactusBag G I → V
  at_root : before root = w
  root_single : root.supp.Subsingleton
  edge : ∀ b, G.Adj (site b).val.val (before b)
  prev : ∀ b, b ≠ root → ∃ x : ↥(Iᶜ : Set V), before b = x.val ∧
    bagOf (InsideGraph G I) x = parents.parent b

private theorem exists_bridge_entries {V : Type*} {G : SimpleGraph V} {I : Set V}
    (hc : CactusComplement G I) (h : TriangleBags G I) {w : V} (hw : w ∈ I)
    (facts : BridgeTreeFacts (InsideGraph G I)) : Nonempty (BridgeEntries G I w) := by
  classical
  obtain ⟨v, hv⟩ : (G.neighborSet w).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hc.cubic hw]; decide)
  have hadj : G.Adj w v := hv
  let x : ↥(Iᶜ : Set V) := ⟨v, fun hz => hc.independent hw hz hadj⟩
  let r := bagOf (InsideGraph G I) x
  let u : r.supp := ⟨x, rfl⟩
  have hr : r.supp.Subsingleton := (h r).elim id (fun hbad => (hbad.2 ⟨u, ⟨w, hw⟩, hadj.symm⟩).elim)
  obtain ⟨P⟩ := exists_tree_parents facts.tree r
  have data (b : CactusBag G I) : ∃ e : b.supp, ∃ p : V, G.Adj e.val.val p ∧
      (b = r → p = w) ∧ (b ≠ r → ∃ z : ↥(Iᶜ : Set V), p = z.val ∧
        bagOf (InsideGraph G I) z = P.parent b) := by
    by_cases hb : b = r
    · subst b
      exact ⟨u, w, hadj.symm, fun _ => rfl, fun hn => (hn rfl).elim⟩
    · obtain ⟨⟨s, z⟩, ⟨hsz, hs, hz⟩, _⟩ := facts.lift (P.step hb).1
      exact ⟨⟨s, hs⟩, z.val, hsz, fun he => (hb he).elim, fun _ => ⟨z, rfl, hz⟩⟩
  choose site before hdata using data
  exact ⟨⟨r, P, site, before, (hdata r).2.1 rfl, hr, fun b => (hdata b).1,
    fun b => (hdata b).2.2⟩⟩

private theorem BridgeEntries.child_edge {V : Type*} {G : SimpleGraph V} {I : Set V} {w : V}
    (d : BridgeEntries G I w) (facts : BridgeTreeFacts (InsideGraph G I)) {b c : CactusBag G I}
    (hc : c ≠ d.root) (hpc : d.parents.parent c = b) {s z : ↥(Iᶜ : Set V)}
    (hadj : (InsideGraph G I).Adj s z) (hs : bagOf (InsideGraph G I) s = b)
    (hz : bagOf (InsideGraph G I) z = c) : (d.site c).val = z ∧ d.before c = s.val := by
  obtain ⟨p, hbefore, hp⟩ := d.prev c hc
  have hstep : (InsideGraph G I).Adj (d.site c).val p := by
    change G.Adj (d.site c).val.val p.val
    rw [← hbefore]
    exact d.edge c
  have he : (z, s) = ((d.site c).val, p) := (facts.lift (d.parents.step hc).1).unique
    ⟨hadj.symm, hz, hs.trans hpc.symm⟩ ⟨hstep, (d.site c).property, hp⟩
  exact ⟨(congrArg Prod.fst he).symm, hbefore.trans (congrArg (fun e => e.2.val) he).symm⟩

private theorem BridgeEntries.next_of_edge {V : Type*} {G : SimpleGraph V} {I : Set V} {w : V}
    (d : BridgeEntries G I w) (facts : BridgeTreeFacts (InsideGraph G I)) {b : CactusBag G I}
    (s : b.supp) (z : ↥(Iᶜ : Set V)) (hadj : (InsideGraph G I).Adj s.val z)
    (hne : bagOf (InsideGraph G I) z ≠ b)
    (hkeep : (s.val.val, z.val) ≠ ((d.site b).val.val, d.before b)) :
    let c := bagOf (InsideGraph G I) z
    c ≠ d.root ∧ d.parents.parent c = b ∧ (d.site c).val = z ∧ d.before c = s.val.val := by
  let c := bagOf (InsideGraph G I) z
  have hs : bagOf (InsideGraph G I) s.val = b := s.property
  have hQ : (bridgeTree (InsideGraph G I)).Adj b c := by
    rw [← hs]
    exact SimpleGraph.map_adj_apply' hadj (fun he => hne (he.symm.trans hs))
  obtain hback | hforward := d.parents.orient hQ
  · have hb : b ≠ d.root := fun h => hne (hback.symm.trans ((congrArg d.parents.parent h).trans
        (d.parents.root.trans h.symm)))
    obtain ⟨hsite, hbefore⟩ := d.child_edge facts hb hback hadj.symm rfl hs
    exact (hkeep (Prod.ext (congrArg Subtype.val hsite).symm hbefore.symm)).elim
  · have hc : c ≠ d.root := fun h => hne (h.trans (d.parents.root.symm.trans
        ((congrArg d.parents.parent h.symm).trans hforward)))
    exact ⟨hc, hforward, d.child_edge facts hc hforward hadj hs rfl⟩

/-- Turn an optional neighbouring vertex into an empty slot, an exterior contact, or a slot for
its home bag. -/
private def layoutSlotOf {V B : Type*} (home : V → Option B) : Option V → LayoutSlot V B
  | none => .empty
  | some v => match home v with
    | none => .outside v
    | some b => .child b

private theorem slot_child_iff {V B : Type*} (home : V → Option B) (o : Option V) (c : B) :
    (layoutSlotOf home o).childBag = some c ↔ ∃ z, o = some z ∧ home z = some c := by
  cases o with
  | none => simp [layoutSlotOf, LayoutSlot.childBag]
  | some z => cases h : home z <;> simp [layoutSlotOf, LayoutSlot.childBag, h]

private theorem slot_outside_iff {V B : Type*} (home : V → Option B) (o : Option V) (z : V) :
    layoutSlotOf home o = .outside z ↔ o = some z ∧ home z = none := by
  cases o with
  | none => simp [layoutSlotOf]
  | some x => cases hx : home x <;> simp [layoutSlotOf, hx] <;> grind

private theorem slot_label {V B : Type*} (home : V → Option B) (entry : B → V) (o : Option V)
    (h : ∀ z c, o = some z → home z = some c → entry c = z) :
    (layoutSlotOf home o).label entry = o := by
  cases o with
  | none => rfl
  | some z =>
    cases hc : home z with
    | none => simp [layoutSlotOf, hc, LayoutSlot.label]
    | some b => simp [layoutSlotOf, hc, LayoutSlot.label, h z b rfl hc]

/-- Attach the vertex names of a physical frame to the child bags in the rooted decomposition. -/
private def PhysicalFrame.locate {V B : Type*} (f : PhysicalFrame V) (home : V → Option B)
    (v : V) : LayoutFrame V B := ⟨v, f.triangle, layoutSlotOf home f.left, layoutSlotOf home f.right⟩

private theorem physical_tip_iff {V : Type*} (f : PhysicalFrame V) (v x z : V) :
    (x, z) ∈ f.tips v ↔ (x = f.leftParent v ∧ f.left = some z) ∨
      (x = f.rightParent v ∧ f.right = some z) := by
  cases hl : f.left <;> cases hr : f.right <;> simp [PhysicalFrame.tips, hl, hr] <;> grind

private theorem physical_children {V B : Type*} (f : PhysicalFrame V) (home : V → Option B)
    (v : V) (c : B) : c ∈ (f.locate home v).children ↔ ∃ x z, (x, z) ∈ f.tips v ∧ home z = some c := by
  simp only [LayoutFrame.children, PhysicalFrame.locate, List.mem_append, Option.mem_toList,
    slot_child_iff, physical_tip_iff]
  grind

private theorem physical_children_nodup {V B : Type*} (f : PhysicalFrame V) (home : V → Option B)
    (v : V) (hn : (f.tips v).Nodup) (hj : ∀ x z x' z' c, (x, z) ∈ f.tips v →
      (x', z') ∈ f.tips v → home z = some c → home z' = some c → (x, z) = (x', z')) :
    (f.locate home v).children.Nodup := by
  let l := (layoutSlotOf home f.left).childBag
  let r := (layoutSlotOf home f.right).childBag
  change (l.toList ++ r.toList).Nodup
  have distinct (c : B) (hl : l = some c) (hr : r = some c) : False := by
    obtain ⟨z, hz, hz'⟩ := (slot_child_iff home f.left c).mp hl
    obtain ⟨y, hy, hy'⟩ := (slot_child_iff home f.right c).mp hr
    have hpair := hj _ z _ y c ((physical_tip_iff ..).mpr (Or.inl ⟨rfl, hz⟩))
      ((physical_tip_iff ..).mpr (Or.inr ⟨rfl, hy⟩)) hz' hy'
    simp [PhysicalFrame.tips, hz, hy, hpair] at hn
  cases hl : l with
  | none => cases r <;> simp
  | some a =>
    cases hr : r with
    | none => simp
    | some b => simpa using (fun h : a = b => distinct b (hl.trans (congrArg some h)) hr)

private theorem PhysicalFrame.locate_rows {V B : Type*} (f : PhysicalFrame V) (home : V → Option B)
    (entry : B → V) (v p : V) (h : ∀ x z c, (x, z) ∈ f.tips v → home z = some c → entry c = z) :
    (f.locate home v).rows entry p = f.rows v p := by
  have hl := slot_label home entry f.left fun z c hz => h _ z c ((physical_tip_iff ..).mpr
    (Or.inl ⟨rfl, hz⟩))
  have hr := slot_label home entry f.right fun z c hz => h _ z c ((physical_tip_iff ..).mpr
    (Or.inr ⟨rfl, hz⟩))
  cases ht : f.triangle <;> simp [PhysicalFrame.locate, LayoutFrame.rows, PhysicalFrame.rows, ht, hl, hr]

/-- Root the tree of points and red-free triangles at a neighbour of the
restored centre. Its two other spokes give the two marks. -/
theorem exists_centre_layout {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v, deg G v ≤ 3) {I : Set (Fin n)} (hc : CactusComplement G I)
    (h : TriangleBags G I) {w : Fin n} (hw : w ∈ I) :
    Nonempty (CentreLayout G I w) := by
  classical
  let J := InsideGraph G I
  let B := CactusBag G I
  let : Fintype B := Fintype.ofFinite _
  have facts := bridge_tree_facts (G := J) hc.connected
  obtain ⟨d⟩ := exists_bridge_entries hc h hw facts
  let entry (b : B) := (d.site b).val.val
  have contains (b : B) (x : ↥(Iᶜ : Set (Fin n))) : BagContains b x.val ↔ bagOf J x = b := by
    constructor
    · rintro ⟨s, hs⟩
      have he : s.val = x := Subtype.ext hs
      exact (congrArg (bagOf J) he).symm.trans s.property
    · exact fun he => ⟨⟨x, he⟩, rfl⟩
  let home (x : Fin n) : Option B := if hi : x ∈ I then none else some (bagOf J ⟨x, hi⟩)
  have hnone (x : Fin n) : home x = none ↔ x ∈ I := by by_cases hi : x ∈ I <;> simp [home, hi]
  have hbag (b : B) (x : Fin n) : home x = some b ↔ BagContains b x := by
    by_cases hi : x ∈ I
    · simp [home, hi]
      rintro ⟨s, rfl⟩
      exact s.val.property hi
    · simpa [home, hi] using (contains b ⟨x, hi⟩).symm
  have before_out (b : B) : ¬BagContains b (d.before b) := by
    by_cases hb : b = d.root
    · subst b
      rw [d.at_root]
      rintro ⟨s, hs⟩
      exact s.val.property (by rw [hs]; exact hw)
    · obtain ⟨p, hp, hparent⟩ := d.prev b hb
      rw [hp, contains]
      exact fun he => (d.parents.step hb).1.ne (he.symm.trans hparent)
  choose raw fits using fun b => exists_physical_frame hdeg h b (d.site b) (d.before b) (d.edge b)
    (before_out b)
  have tip (b : B) (x z : Fin n) (c : B) (ht : (x, z) ∈ (raw b).tips (entry b))
      (hh : home z = some c) : c ≠ d.root ∧ d.parents.parent c = b ∧ entry c = z ∧ d.before c = x := by
    obtain ⟨⟨s, rfl⟩, hadj, hnot, hkeep⟩ := ((fits b).all_tips x z).mp ht
    obtain ⟨z', rfl⟩ := (hbag c z).mp hh
    have ha : (InsideGraph G I).Adj s.val z'.val := hadj
    have hn := fun he => hnot ((contains b z'.val).mpr he)
    have hnext := d.next_of_edge facts s z'.val ha hn hkeep
    dsimp only at hnext
    have hz : bagOf J z'.val = c := z'.property
    change bagOf (InsideGraph G I) z'.val = c at hz
    rw [hz] at hnext
    exact ⟨hnext.1, hnext.2.1, congrArg Subtype.val hnext.2.2.1, hnext.2.2.2⟩
  have every (b c : B) (hr : c ≠ d.root) (hpc : d.parents.parent c = b) :
      ∃ x z, (x, z) ∈ (raw b).tips (entry b) ∧ home z = some c := by
    obtain ⟨x, hbef, hbagx⟩ := d.prev c hr
    have hcb : c ≠ b := hpc ▸ (d.parents.step hr).1.ne
    have outer : ¬BagContains b (entry c) := fun hs => hcb ((d.site c).property.symm.trans
      ((contains b (d.site c).val).mp hs))
    have hfar : (x.val, entry c) ≠ (entry b, d.before b) := by
      intro hpair
      have htarget : entry c = d.before b := congrArg Prod.snd hpair
      by_cases hb : b = d.root
      · have hcw : entry c = w := htarget.trans ((congrArg d.before hb).trans d.at_root)
        exact (d.site c).val.property (by change entry c ∈ I; rw [hcw]; exact hw)
      · obtain ⟨p, hp, hpB⟩ := d.prev b hb
        have he : (d.site c).val = p := Subtype.ext (htarget.trans hp)
        have hcp : c = d.parents.parent b := (d.site c).property.symm.trans ((congrArg (bagOf J) he).trans hpB)
        have h₁ := (d.parents.step hr).2
        have h₂ := (d.parents.step hb).2
        rw [hpc] at h₁
        rw [← hcp] at h₂
        omega
    refine ⟨x.val, entry c, ((fits b).all_tips _ _).mpr ⟨(contains b x).mpr (hbagx.trans hpc),
      ?_, outer, hfar⟩, (hbag c _).mpr ⟨d.site c, rfl⟩⟩
    rw [← hbef]
    exact (d.edge c).symm
  have noRed (b : B) (hb : (raw b).triangle.isSome) (x z : Fin n)
      (ht : (x, z) ∈ (raw b).tips (entry b)) (hi : z ∈ I) : False := by
    obtain ⟨⟨s, hs⟩, ha, _, _⟩ := ((fits b).all_tips _ _).mp ht
    exact (fits b).red_free hb ⟨s, ⟨z, hi⟩, by simpa [hs] using ha⟩
  let frame (b : B) := (raw b).locate home (entry b)
  have row_eq (b : B) : (frame b).rows (fun c => (frame c).entry) (d.before b) =
      (raw b).rows (entry b) (d.before b) :=
    (raw b).locate_rows home entry _ _ fun x z c ht hh => (tip b x z c ht hh).2.2.1
  have hchild (b c : B) : c ∈ (frame b).children ↔ c ≠ d.root ∧ d.parents.parent c = b := by
    rw [show (frame b).children = ((raw b).locate home (entry b)).children from rfl, physical_children]
    refine ⟨?_, fun hp => every b c hp.1 hp.2⟩
    rintro ⟨x, z, ht, hh⟩
    exact ⟨(tip b x z c ht hh).1, (tip b x z c ht hh).2.1⟩
  apply LayoutPlan.layout (B := B) (w := w) (G := G) (I := I) _ hw (hc.cubic hw)
    (fun x hax hxi => hc.independent hw hxi hax)
  refine {
    root := d.root
    parent := d.parents.parent
    depth := (bridgeTree J).dist d.root
    frame := frame
    before := d.before
    home := home
    before_root := d.at_root
    root_point := (fits d.root).point d.root_single
    unique_children := ?_
    all_children := hchild
    below := ?_
    from_left := ?_
    from_right := ?_
    home_outside := hnone
    names := ?_
    stars := ?_
    outside := ?_
    single_mark := ?_
    triangle_inside := ?_ }
  · intro b
    apply physical_children_nodup _ _ _ (fits b).unique_tips
    intro x z x' z' c ht ht' hh hh'
    have ha := (tip b x z c ht hh).2.2
    have hb := (tip b x' z' c ht' hh').2.2
    exact Prod.ext (ha.2.symm.trans hb.2) (ha.1.symm.trans hb.1)
  · intro b c hc'
    obtain ⟨hne, hpc⟩ := (hchild b c).mp hc'
    simpa [hpc] using (d.parents.step hne).2
  · intro b c he
    obtain ⟨z, hz, hh⟩ := (slot_child_iff home (raw b).left c).mp he
    exact (tip b _ z c ((physical_tip_iff ..).mpr (Or.inl ⟨rfl, hz⟩)) hh).2.2.2
  · intro b c he
    obtain ⟨z, hz, hh⟩ := (slot_child_iff home (raw b).right c).mp he
    exact (tip b _ z c ((physical_tip_iff ..).mpr (Or.inr ⟨rfl, hz⟩)) hh).2.2.2
  · intro b
    dsimp only
    rw [row_eq]
    exact ⟨(fits b).nodup, fun z => ((fits b).owns z).trans (hbag b z).symm⟩
  · intro b x ns hrow
    rw [row_eq] at hrow
    exact (fits b).stars x ns hrow
  · intro b z hh
    rcases hh with hl | hr
    · exact (hnone z).mp (((slot_outside_iff home _ z).mp hl).2)
    · exact (hnone z).mp (((slot_outside_iff home _ z).mp hr).2)
  · rintro b ⟨hl, hr⟩
    have hh := ((slot_outside_iff home (raw b).left w).mp hl).1
    have hh' := ((slot_outside_iff home (raw b).right w).mp hr).1
    cases ht : (raw b).triangle with
    | none =>
      have hn := (fits b).unique_tips
      simp [PhysicalFrame.tips, hh, hh', PhysicalFrame.leftParent, PhysicalFrame.rightParent, ht] at hn
    | some pair =>
      exact noRed b (by simp [ht]) _ w ((physical_tip_iff ..).mpr (Or.inl ⟨rfl, hh⟩)) hw
  · intro b htri z
    constructor
    · intro hl
      obtain ⟨hh, hh'⟩ := (slot_outside_iff home (raw b).left z).mp hl
      exact noRed b htri _ z ((physical_tip_iff ..).mpr (Or.inl ⟨rfl, hh⟩)) ((hnone z).mp hh')
    · intro hr
      obtain ⟨hh, hh'⟩ := (slot_outside_iff home (raw b).right z).mp hr
      exact noRed b htri _ z ((physical_tip_iff ..).mpr (Or.inr ⟨rfl, hh⟩)) ((hnone z).mp hh')

end SubcubicLocallyIrregular
