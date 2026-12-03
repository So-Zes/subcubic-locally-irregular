import SubcubicLocallyIrregular.Ports.MarkedArm
import SubcubicLocallyIrregular.Ports.ThetaTables

/-!
# The first split of a pair of marks

Trace the common stem to the point or triangle where the marks separate. The stem and the two
marked paths give a three-arm junction, whose endpoint states determine a realization of the
branch. See Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular.Ports

private theorem triangle_swap_first {x y z : Option Port} (h : triangle ![x, y, z]) :
    triangle ![y, x, z] := by
  obtain ⟨c, hrow, hedge⟩ := h
  refine ⟨![c 0, c 2, c 1], ?_, ?_⟩
  · intro i p hp
    fin_cases i
    · exact (hrow 1 p hp).trans (pin_pair_comm _ _ _)
    · exact (hrow 0 p hp).trans (pin_pair_comm _ _ _)
    · exact (hrow 2 p hp).trans (pin_pair_comm _ _ _)
  · intro i
    fin_cases i
    · exact (hedge 0).symm
    · exact (hedge 2).symm
    · exact (hedge 1).symm

private theorem tile_swap {t : Tile} {p q : Port} (h : tile t p q) : tile t q p := by
  cases t with
  | point s =>
    exact (by decide : ∀ (s : Site) (p q : Port), site s p q → site s q p) s p q h
  | triangular d =>
    cases d with
    | none => exact triangle_swap_first h
    | some d =>
      obtain ⟨r, hc, hd, ht⟩ := h
      exact ⟨r, hc, hd, triangle_swap_first ht⟩

private theorem arm_snoc {t : Tile} {ss : List Tile} {p q b z : Port}
    (h : arm ss p q) (ht : tile t q b) (hl : link b z) : arm (ss ++ [t]) p z := by
  induction ss generalizing p with
  | nil => exact ⟨q, b, h, ht, hl⟩
  | cons s ss ih =>
    obtain ⟨x, y, hx, hy, tail⟩ := h
    exact ⟨x, y, hx, hy, ih tail⟩

private theorem arm_reverse {ss : List Tile} {p q : Port} (h : arm ss p q) :
    arm ss.reverse q p := by
  induction ss generalizing p with
  | nil => exact ⟨h.1.symm, h.2.symm⟩
  | cons t ss ih =>
    obtain ⟨x, y, hx, ht, tail⟩ := h
    rw [List.reverse_cons]
    exact arm_snoc (ih tail) (tile_swap ht) ⟨hx.1.symm, hx.2.symm⟩

/-- The three arms from the first separating node to the parent and two marks, with their joint
realization in the branch. -/
private structure Fork (t : Branch) where
  tri : Bool
  stem : List Tile
  left : List Tile
  right : List Tile
  distinct : ¬(left = [] ∧ right = [])
  left_direct : stem = [] → left = [] → ∃ b r, t = .node b .mark r
  right_direct : stem = [] → right = [] → ∃ b l, t = .node b l .mark
  realize : ∀ {a b c x y z : Port}, arm stem a x → arm left y b → arm right z c →
    nodePorts tri x (some y) (some z) → ∃ p, link a p ∧ t.eval [b, c] (some p)

private theorem branch_fork (t : Branch) (ht : t.regular) (hm : t.marks = 2) :
    Nonempty (Fork t) := by
  induction t with
  | missing => simp [Branch.marks] at hm
  | red => simp [Branch.marks] at hm
  | mark => simp [Branch.marks] at hm
  | node tri l r il ir =>
    obtain ⟨hl, hr, hseparate, htri⟩ := ht
    change l.marks + r.marks = 2 at hm
    by_cases h0 : l.marks = 0
    · have h2 : r.marks = 2 := by omega
      obtain ⟨f⟩ := ir hr h2
      obtain ⟨cap, _, hred, hc⟩ := closed_branch_cap l h0
      refine ⟨⟨f.tri, branchTile tri cap :: f.stem, f.left, f.right, f.distinct,
        by simp, by simp, ?_⟩⟩
      intro a b c x y z hstem hleft hright hj
      obtain ⟨u, v, hau, huv, htail⟩ := hstem
      obtain ⟨q, hvq, he⟩ := f.realize htail hleft hright hj
      obtain ⟨o, s, hn, hos, hs⟩ := cap_tile_node tri cap
        (fun ht h => (htri ht).2.2.1 (hred h)) huv
      exact ⟨u, hau, o, some v, s, some q, nodePorts_swap hn, hos, hvq,
        by simpa [h0] using hc s hs, by simpa [h0] using he⟩
    by_cases hr0 : r.marks = 0
    · have h2 : l.marks = 2 := by omega
      obtain ⟨f⟩ := il hl h2
      obtain ⟨cap, _, hred, hc⟩ := closed_branch_cap r hr0
      refine ⟨⟨f.tri, branchTile tri cap :: f.stem, f.left, f.right, f.distinct,
        by simp, by simp, ?_⟩⟩
      intro a b c x y z hstem hleft hright hj
      obtain ⟨u, v, hau, huv, htail⟩ := hstem
      obtain ⟨q, hvq, he⟩ := f.realize htail hleft hright hj
      obtain ⟨o, s, hn, hos, hs⟩ := cap_tile_node tri cap
        (fun ht h => (htri ht).2.2.2 (hred h)) huv
      exact ⟨u, hau, some v, o, some q, s, hn, hvq, hos,
        by simpa [h2] using he, by simpa [h2] using hc s hs⟩
    · have hl1 : l.marks = 1 := by omega
      have hr1 : r.marks = 1 := by omega
      obtain ⟨s, hs, hls⟩ := one_mark_arm l hl hl1
      obtain ⟨t, ht, hrs⟩ := one_mark_arm r hr hr1
      refine ⟨⟨tri, [], s, t, fun h => hseparate ⟨hs.mp h.1, ht.mp h.2⟩,
        fun _ h => ⟨tri, r, by rw [hs.mp h]⟩, fun _ h => ⟨tri, l, by rw [ht.mp h]⟩, ?_⟩⟩
      intro a b c x y z hstem hleft hright hj
      obtain ⟨u, hyu, hu⟩ := hls y b hleft
      obtain ⟨v, hzv, hv⟩ := hrs z c hright
      exact ⟨x, hstem, some y, some z, some u, some v, hj, hyu, hzv,
        by simpa [hl1] using hu, by simpa [hl1] using hv⟩

private theorem hub_node {tri : Bool} {b : Fin 3 → Port}
    (h : if tri then triangle (fun i => some (b i)) else star b) :
    nodePorts tri (b 0) (some (b 1)) (some (b 2)) := by
  cases tri with
  | false =>
    change star b at h
    refine ⟨h 0, ?_, ?_⟩
    · rintro a he
      obtain rfl := Option.some.inj he
      exact (h 1).trans (pin_pair_comm _ _ _)
    · rintro a he
      obtain rfl := Option.some.inj he
      exact h 2
  | true =>
    have eq : ![some (b 0), some (b 1), some (b 2)] = (fun i => some (b i)) := by
      funext i
      fin_cases i <;> rfl
    change triangle ![some (b 0), some (b 1), some (b 2)]
    rwa [eq]

/-- Two labelled ends below a third, ordinary root can be connected at a
single cubic star, using the three-arm criterion. -/
theorem two_mark_star {l r : Branch} (ht : (Branch.node false l r).regular)
    (hm : l.marks + r.marks = 2) (hl : l ≠ .mark) (hr : r ≠ .mark)
    (hθ : ThetaLaw) :
    ∃ (a : Fin 3 → Port) (p : Port), star a ∧ link (a 0) p ∧
      (Branch.node false l r).eval [a 1, a 2] (some p) := by
  obtain ⟨f⟩ := branch_fork (.node false l r) ht hm
  have hsl : ¬(f.stem = [] ∧ f.left = []) := by
    rintro ⟨s, t⟩
    obtain ⟨_, _, he⟩ := f.left_direct s t
    exact hl (Branch.node.inj he).2.1
  have hsr : ¬(f.stem = [] ∧ f.right = []) := by
    rintro ⟨s, t⟩
    obtain ⟨_, _, he⟩ := f.right_direct s t
    exact hr (Branch.node.inj he).2.2
  let words : Fin 3 → List Tile := ![f.stem, f.left.reverse, f.right.reverse]
  have direct (i j : Fin 3) (hi : words i = []) (hj : words j = []) : i = j := by
    have hlr := f.distinct
    fin_cases i <;> fin_cases j <;> simp_all [words]
  obtain ⟨a, b, ha, hb, paths⟩ := hθ words direct f.tri
  obtain ⟨p, hlink, he⟩ := f.realize (paths 0)
    (by simpa [words] using arm_reverse (paths 1))
    (by simpa [words] using arm_reverse (paths 2)) (hub_node hb)
  exact ⟨a, p, ha, hlink, he⟩

end SubcubicLocallyIrregular.Ports
