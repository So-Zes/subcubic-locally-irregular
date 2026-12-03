import SubcubicLocallyIrregular.Ports.PlantedModel

/-!
# Counting contacts of a restored centre

Count occurrences of the centre in the complete neighbour lists. The incoming edge accounts for
one neighbour, leaving two marks. Neither immediate slot at the root can itself be a mark. See
Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular

private theorem branch_mark_count {V : Type*} [DecidableEq V] (w : V) (t : Planted V)
    (p : V) (hp : p ≠ w) (hw : w ∉ (t.rosters p).map Prod.fst) :
    ((t.rosters p).flatMap Prod.snd).count w + t.first.toList.count w = (t.shape w).marks := by
  induction t generalizing p with
  | empty => rfl
  | outside v =>
    by_cases hv : v = w <;>
      simp [Planted.rosters, Planted.first, Planted.shape, Ports.Branch.marks, hv]
  | point v l r ihl ihr =>
    have hs : w ≠ v ∧ w ∉ (l.rosters v).map Prod.fst ∧ w ∉ (r.rosters v).map Prod.fst := by
      simpa [Planted.rosters] using hw
    have hl := ihl v hs.1.symm hs.2.1
    have hr := ihr v hs.1.symm hs.2.2
    simp only [Planted.first] at hl hr
    simp [Planted.rosters, Planted.first, Planted.shape, Ports.Branch.marks, hp, hs.1.symm]
    omega
  | triangle v a b l r ihl ihr =>
    have hs : w ≠ v ∧ w ≠ a ∧ w ≠ b ∧
        w ∉ (l.rosters a).map Prod.fst ∧ w ∉ (r.rosters b).map Prod.fst := by
      simpa [Planted.rosters] using hw
    have hl := ihl a hs.2.1.symm hs.2.2.2.1
    have hr := ihr b hs.2.2.1.symm hs.2.2.2.2
    simp only [Planted.first] at hl hr
    simp [Planted.rosters, Planted.first, Planted.shape, Ports.Branch.marks, hp,
      hs.1.symm, hs.2.1.symm, hs.2.2.1.symm]
    omega

private theorem first_of_mark {V : Type*} [DecidableEq V] (w : V) (t : Planted V)
    (hm : t.shape w = .mark) : t.first = some w := by
  cases t with
  | empty | point | triangle => contradiction
  | outside v =>
    by_cases hv : v = w
    · simp [Planted.first, hv]
    · simp [Planted.shape, hv] at hm

private theorem count_complete_rows {V : Type*} [DecidableEq V] (w : V)
    (p : V → Bool) (rs : List (V × List V))
    (hp : ∀ x ns, (x, ns) ∈ rs → ns.Nodup ∧ (p x = true ↔ w ∈ ns)) :
    (rs.flatMap Prod.snd).count w = ((rs.map Prod.fst).filter p).length := by
  induction rs with
  | nil => rfl
  | cons pair rs ih =>
    obtain ⟨x, ns⟩ := pair
    obtain ⟨hn, hs⟩ := hp x ns (by simp)
    have hr := ih fun y ys hy => hp y ys (List.mem_cons_of_mem _ hy)
    cases hx : p x with
    | true =>
      have hc := List.count_eq_one_of_mem hn (hs.mp hx)
      simp [hx, hc, hr, Nat.add_comm]
    | false =>
      have hc := List.count_eq_zero_of_not_mem (fun hm => Bool.noConfusion (hx.symm.trans (hs.mpr hm)))
      simp [hx, hc, hr]

/-- The root is one of the restored centre's three neighbours. The two remaining contacts occur
below the root, and neither child slot of the root is itself a mark. -/
theorem marks_of_complete_rosters {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (I : Set V) (w v : V) (l r : Planted V) (hw : w ∈ I)
    (hw3 : (G.neighborSet w).ncard = 3) (hi : ∀ x, G.Adj w x → x ∉ I)
    (once : (((Planted.point v l r).rosters w).map Prod.fst).Nodup)
    (covers : ∀ x, x ∈ ((Planted.point v l r).rosters w).map Prod.fst ↔ x ∉ I)
    (stars : ∀ x ns, (x, ns) ∈ (Planted.point v l r).rosters w →
      ns.Nodup ∧ ∀ y, G.Adj x y ↔ y ∈ ns) :
    (l.shape w).marks + (r.shape w).marks = 2 ∧ l.shape w ≠ .mark ∧ r.shape w ≠ .mark := by
  classical
  let t := Planted.point v l r
  let rs := t.rosters w
  let pick (x : V) := decide (G.Adj w x)
  have hclass (x : V) (ns : List V) (hr : (x, ns) ∈ rs) :
      ns.Nodup ∧ (pick x = true ↔ w ∈ ns) := by
    obtain ⟨hn, hs⟩ := stars x ns hr
    exact ⟨hn, (decide_eq_true_iff).trans ((G.adj_comm w x).trans (hs w))⟩
  let selected := (rs.map Prod.fst).filter pick
  have hset : (selected.toFinset : Set V) = G.neighborSet w := by
    ext x
    change x ∈ selected.toFinset ↔ G.Adj w x
    simp only [selected, List.mem_toFinset, List.mem_filter, pick, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨(covers x).mpr (hi x hx), hx⟩⟩
  have hcard := (Set.ncard_coe_finset selected.toFinset).symm.trans (congrArg Set.ncard hset)
  have hlength : selected.length = 3 :=
    (List.toFinset_card_of_nodup (once.filter pick)).symm.trans (hcard.trans hw3)
  have hcount := (count_complete_rows w pick rs hclass).trans hlength
  have hw0 : w ∉ rs.map Prod.fst := fun h => (covers w).mp h hw
  have hs : w ≠ v ∧ w ∉ (l.rosters v).map Prod.fst ∧ w ∉ (r.rosters v).map Prod.fst := by
    simpa [rs, t, Planted.rosters] using hw0
  have hl := branch_mark_count w l v hs.1.symm hs.2.1
  have hr := branch_mark_count w r v hs.1.symm hs.2.2
  simp [rs, t, Planted.rosters] at hcount
  have hrow := (stars v (w :: (l.first.toList ++ r.first.toList))
    (by simp [Planted.rosters])).1
  have hfree := (List.nodup_cons.mp hrow).1
  refine ⟨by omega, fun h => hfree ?_, fun h => hfree ?_⟩
  · simp [first_of_mark w l h]
  · simp [first_of_mark w r h]

end SubcubicLocallyIrregular
