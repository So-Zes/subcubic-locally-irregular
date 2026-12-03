import SubcubicLocallyIrregular.Reconstruction.PureCycleCentres

/-!
# Neighbour lists at a point or a triangle

After designating the incoming edge, enumerate the bag vertices, their full stars and all
remaining exterior incidences. These lists give the child slots in the rooted branch. See
Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- The possible third incidences at the far ends of a bag entered from its parent. -/
structure PhysicalFrame (V : Type*) where
  triangle : Option (V × V)
  left : Option V
  right : Option V

/-- The vertex in the bag incident with its left outgoing slot. -/
def PhysicalFrame.leftParent {V : Type*} (f : PhysicalFrame V) (v : V) : V :=
  (f.triangle.map Prod.fst).getD v

/-- The vertex in the bag incident with its right outgoing slot. -/
def PhysicalFrame.rightParent {V : Type*} (f : PhysicalFrame V) (v : V) : V :=
  (f.triangle.map Prod.snd).getD v

/-- The neighbour list of each vertex of the bag, with its incoming edge designated. -/
def PhysicalFrame.rows {V : Type*} (f : PhysicalFrame V) (v p : V) : List (V × List V) :=
  match f.triangle with
  | none => [(v, p :: (f.left.toList ++ f.right.toList))]
  | some (a, b) => [(v, [p, a, b]), (a, v :: b :: f.left.toList), (b, v :: a :: f.right.toList)]

/-- The ordered ends of the outgoing incidences, omitting absent slots. -/
def PhysicalFrame.tips {V : Type*} (f : PhysicalFrame V) (v : V) : List (V × V) :=
  (f.left.map (fun z => (f.leftParent v, z))).toList ++
    (f.right.map (fun z => (f.rightParent v, z))).toList

/-- The named original vertex belongs to this component of the nonbridge core. -/
def BagContains {V : Type*} {G : SimpleGraph V} {I : Set V} (b : CactusBag G I) (x : V) : Prop :=
  ∃ y : b.supp, y.val.val = x

/-- The frame lists precisely the vertices, neighbours and outgoing incidences of the bag, each
without repetition. -/
structure PhysicalFrame.Fits {V : Type*} (f : PhysicalFrame V) {G : SimpleGraph V} {I : Set V}
    (b : CactusBag G I) (v p : V) : Prop where
  point : b.supp.Subsingleton → f.triangle = none
  red_free : f.triangle.isSome → ¬BagSpoke b
  nodup : ((f.rows v p).map Prod.fst).Nodup
  owns : ∀ z, z ∈ (f.rows v p).map Prod.fst ↔ BagContains b z
  stars : ∀ x ns, (x, ns) ∈ f.rows v p → ns.Nodup ∧ ∀ z, G.Adj x z ↔ z ∈ ns
  unique_tips : (f.tips v).Nodup
  all_tips : ∀ x z, (x, z) ∈ f.tips v ↔ BagContains b x ∧ G.Adj x z ∧
    ¬BagContains b z ∧ (x, z) ≠ (v, p)

private theorem single_frame {V : Type*} {G : SimpleGraph V} {I : Set V} {b : CactusBag G I}
    {v p : V} (l r : Option V) (owns : ∀ z, BagContains b z ↔ z = v)
    (hn : (p :: (l.toList ++ r.toList)).Nodup)
    (he : ∀ z, G.Adj v z ↔ z ∈ p :: (l.toList ++ r.toList)) :
    (PhysicalFrame.mk none l r).Fits b v p := by
  let rest := l.toList ++ r.toList
  have hrest : (PhysicalFrame.mk none l r).tips v = rest.map (fun z => (v, z)) := by
    cases l <;> cases r <;> rfl
  obtain ⟨hparent, hnd⟩ := List.nodup_cons.mp hn
  refine ⟨fun _ => rfl, by simp, by simp [PhysicalFrame.rows], ?_, ?_, ?_, ?_⟩
  · intro z
    simp [PhysicalFrame.rows, owns]
  · intro x ns h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨hn, he⟩
  · rw [hrest]
    exact hnd.map (fun _ _ h => (Prod.mk.inj h).2)
  · intro x z
    rw [hrest, List.mem_map, owns, owns]
    constructor
    · rintro ⟨y, hy, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hzy := (he y).mpr (List.mem_cons_of_mem _ hy)
      exact ⟨rfl, hzy, hzy.ne.symm, fun h => hparent ((Prod.mk.inj h).2 ▸ hy)⟩
    · rintro ⟨rfl, hadj, _, hpair⟩
      have hz := (List.mem_cons.mp ((he z).mp hadj)).resolve_left (fun h => hpair (by rw [h]))
      exact ⟨z, hz, rfl⟩

private theorem singleton_frame_exists {V : Type*} [Finite V] {G : SimpleGraph V} {I : Set V}
    {b : CactusBag G I} {u : b.supp} {p : V} (h : b.supp.Subsingleton)
    (deg : (G.neighborSet u.val.val).ncard ≤ 3) (hp : G.Adj u.val.val p) :
    ∃ f : PhysicalFrame V, f.Fits b u.val.val p := by
  classical
  let v := u.val.val
  have owns (z : V) : BagContains b z ↔ z = v := by
    constructor
    · rintro ⟨y, rfl⟩
      exact congrArg Subtype.val (h y.property u.property)
    · rintro rfl
      exact ⟨u, rfl⟩
  by_cases hmore : ∃ a, G.Adj v a ∧ a ≠ p
  · obtain ⟨a, ha, hap⟩ := hmore
    obtain ⟨r, hr, he⟩ := optional_third_neighbour deg hp ha hap.symm
    refine ⟨⟨none, some a, r⟩, single_frame (some a) r owns ?_ ?_⟩
    · cases r with
      | none => simp [hap.symm]
      | some t =>
        obtain ⟨htp, hta⟩ := hr t rfl
        simp [hap.symm, htp.symm, hta.symm]
    · intro z
      cases r <;> simpa [eq_comm] using he z
  · refine ⟨⟨none, none, none⟩, single_frame none none owns (by simp) ?_⟩
    intro z
    simp only [Option.toList_none, List.nil_append, List.mem_singleton]
    exact ⟨fun hz => by_contra fun hzp => hmore ⟨z, hz, hzp⟩, fun hzp => hzp ▸ hp⟩

private theorem mem_tip {V : Type*} (s x z : V) (o : Option V) :
    (x, z) ∈ (o.map (fun t => (s, t))).toList ↔ x = s ∧ o = some z := by
  cases o <;> simp [eq_comm]

private theorem tri_frame {V : Type*} [Finite V] {G : SimpleGraph V} {I : Set V}
    {b : CactusBag G I} {v a c p : V} (hred : ¬BagSpoke b) (hns : ¬b.supp.Subsingleton)
    (owns : ∀ z, BagContains b z ↔ z = v ∨ z = a ∨ z = c)
    (hva : G.Adj v a) (hvc : G.Adj v c) (hac : G.Adj a c)
    (hd : ∀ x, (G.neighborSet x).ncard ≤ 3) (hp : G.Adj v p) (ho : ¬BagContains b p) :
    ∃ f : PhysicalFrame V, f.Fits b v p := by
  classical
  have hout := mt (owns p).mpr ho
  have hpv : p ≠ v := hp.ne.symm
  have hpa : p ≠ a := fun h => hout (Or.inr (Or.inl h))
  have hpc : p ≠ c := fun h => hout (Or.inr (Or.inr h))
  obtain ⟨o, _, atV⟩ := optional_third_neighbour (hd v) hva hvc hac.ne
  have heo := (((atV p).mp hp).resolve_left hpa).resolve_left hpc
  subst o
  obtain ⟨l, hl, atA⟩ := optional_third_neighbour (hd a) hva.symm hac hvc.ne
  obtain ⟨r, hr, atC⟩ := optional_third_neighbour (hd c) hvc.symm hac.symm hva.ne
  let f : PhysicalFrame V := ⟨some (a, c), l, r⟩
  have left_out (z : V) (hz : l = some z) : ¬BagContains b z := by
    obtain ⟨hnv, hnc⟩ := hl z hz
    have haz : G.Adj a z := (atA z).mpr (.inr (.inr hz))
    exact fun h => (owns z).mp h |>.elim hnv (fun h' => h'.elim haz.ne.symm hnc)
  have right_out (z : V) (hz : r = some z) : ¬BagContains b z := by
    obtain ⟨hnv, hna⟩ := hr z hz
    have hcz : G.Adj c z := (atC z).mpr (.inr (.inr hz))
    exact fun h => (owns z).mp h |>.elim hnv (fun h' => h'.elim hna hcz.ne.symm)
  refine ⟨f, fun h => (hns h).elim, fun _ => hred, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f, PhysicalFrame.rows, hva.ne, hvc.ne, hac.ne]
  · intro z
    simp [f, PhysicalFrame.rows, owns]
  · intro x ns hm
    change (x, ns) ∈ [(v, [p, a, c]), (a, v :: c :: l.toList), (c, v :: a :: r.toList)] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [hpa, hpc, hac.ne], fun z => ?_⟩
      simpa [eq_comm, or_left_comm, or_comm, or_assoc] using atV z
    · constructor
      · cases l with
        | none => simp [hvc.ne]
        | some t =>
          obtain ⟨htv, htc⟩ := hl t rfl
          simp [hvc.ne, htv.symm, htc.symm]
      · intro z
        cases l <;> simpa [eq_comm] using atA z
    · constructor
      · cases r with
        | none => simp [hva.ne]
        | some t =>
          obtain ⟨htv, hta⟩ := hr t rfl
          simp [hva.ne, htv.symm, hta.symm]
      · intro z
        cases r <;> simpa [eq_comm] using atC z
  · cases l <;> cases r <;>
      simp [f, PhysicalFrame.tips, PhysicalFrame.leftParent, PhysicalFrame.rightParent, hac.ne]
  · intro x z
    change (x, z) ∈ (l.map fun q => (a, q)).toList ++ (r.map fun q => (c, q)).toList ↔ _
    rw [List.mem_append, mem_tip, mem_tip]
    constructor
    · rintro (⟨rfl, hz⟩ | ⟨rfl, hz⟩)
      · exact ⟨(owns _).mpr (.inr (.inl rfl)), (atA _).mpr (.inr (.inr hz)), left_out _ hz,
          fun h => hva.ne (Prod.mk.inj h).1.symm⟩
      · exact ⟨(owns _).mpr (.inr (.inr rfl)), (atC _).mpr (.inr (.inr hz)), right_out _ hz,
          fun h => hvc.ne (Prod.mk.inj h).1.symm⟩
    · rintro ⟨hin, hxz, hout', hdiff⟩
      have away := mt (owns z).mpr hout'
      rcases (owns _).mp hin with rfl | rfl | rfl
      · rcases (atV _).mp hxz with he | he | he
        · exact (away (.inr (.inl he))).elim
        · exact (away (.inr (.inr he))).elim
        · exact (hdiff (by rw [Option.some.inj he])).elim
      · exact .inl ⟨rfl, ((atA z).mp hxz).resolve_left (fun h => away (.inl h))
          |>.resolve_left (fun h => away (.inr (.inr h)))⟩
      · exact .inr ⟨rfl, ((atC z).mp hxz).resolve_left (fun h => away (.inl h))
          |>.resolve_left (fun h => away (.inr (.inl h)))⟩

/-- Read the original neighbours of a singleton or triangular bag and enumerate
each incidence leaving it, after removing the edge through which it was entered. -/
theorem exists_physical_frame {n : ℕ} {G : SimpleGraph (Fin n)} (hdeg : ∀ x, deg G x ≤ 3)
    {I : Set (Fin n)} (h : TriangleBags G I) (b : CactusBag G I) (u : b.supp) (p : Fin n)
    (hp : G.Adj u.val.val p) (ho : ¬BagContains b p) :
    ∃ f : PhysicalFrame (Fin n), f.Fits b u.val.val p := by
  classical
  have hd (v : Fin n) : (G.neighborSet v).ncard ≤ 3 := by
    let s := Finset.univ.filter (G.Adj v)
    have he : (s : Set (Fin n)) = G.neighborSet v := by ext; simp [s]
    rw [← he, Set.ncard_coe_finset]
    exact hdeg v
  by_cases hsingle : b.supp.Subsingleton
  · exact singleton_frame_exists hsingle (hd _) hp
  obtain ⟨⟨iso⟩, hred⟩ := (h b).resolve_left hsingle
  let j := iso.symm u
  let e : SimpleGraph.cycleGraph 3 ≃g (bridgeCore (InsideGraph G I)).induce b.supp :=
    (rotate_cycle (k := 0) j).trans iso
  let vertex (i : Fin 3) := (e i).val.val
  have hbase : vertex 0 = u.val.val := by
    change (iso (0 + j)).val.val = u.val.val
    rw [zero_add j]
    exact congrArg (fun y : b.supp => y.val.val) (iso.apply_symm_apply u)
  have edge {i j : Fin 3} (he : (SimpleGraph.cycleGraph 3).Adj i j) :
      G.Adj (vertex i) (vertex j) :=
    ((InsideGraph G I).deleteEdges_le _) (e.map_rel_iff.mpr he)
  have owns (z : Fin n) : BagContains b z ↔ z = vertex 0 ∨ z = vertex 1 ∨ z = vertex 2 := by
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective y
      fin_cases i <;> simp [vertex]
    · rintro (rfl | rfl | rfl)
      · exact ⟨e 0, rfl⟩
      · exact ⟨e 1, rfl⟩
      · exact ⟨e 2, rfl⟩
  rw [← hbase] at hp ⊢
  exact tri_frame hred hsingle owns (edge (i := 0) (j := 1) (by decide))
    (edge (i := 0) (j := 2) (by decide)) (edge (i := 1) (j := 2) (by decide)) hd hp ho

end SubcubicLocallyIrregular
