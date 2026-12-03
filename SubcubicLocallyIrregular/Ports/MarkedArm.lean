import SubcubicLocallyIrregular.Ports.ClosedBranch

/-!
# The path to a single mark

Follow the marked child, absorbing each unmarked sibling into a tile by its boundary response.
Every feasible pair of arm ports then gives a realization of the entire branch. See Section 7 of
the paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- Interpret a closed child's boundary constraint as the third incidence of a point. -/
private def capSite : Cap → Site
  | .missing => .bare
  | .red => .red
  | .blue d => .branch d

/-- The point or triangular tile obtained by keeping a branch's continuing path and its closed
side child. -/
def branchTile (tri : Bool) (c : Cap) : Tile :=
  if tri then .triangular (match c with | .blue d => some d | _ => none)
  else .point (capSite c)

/-- The local port on the side edge of a point with the indicated two main ports. -/
private def spoke (o : Option Hue) (p q : Port) : Option Port :=
  o.map fun c => pin c [p.hue, q.hue]

/-- The port offered at the other end of the side edge by the selected closed-child response. -/
private def remote (a : Cap) (o : Option Hue) : Option Port :=
  match a with
  | .missing => none
  | .red => some ⟨2, 2⟩
  | .blue d => o.map fun c => ⟨c, d⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem spoke_valid : ∀ (a : Cap) (o : Option Hue) (p q : Port),
    third (capSite a) o p.hue q.hue →
    p = pin p.hue (q.hue :: o.toList) → q = pin q.hue (p.hue :: o.toList) →
    nodePorts false p (some q) (spoke o p q) ∧
      matched (spoke o p q) (remote a o) ∧ a.allows (remote a o) := by decide

/-- A realization of a tile gives linked ports for its closed child at the original point or
triangle. -/
theorem cap_tile_node (tri : Bool) (c : Cap) (hred : tri = true → c ≠ .red)
    {p q : Port} (h : tile (branchTile tri c) p q) :
    ∃ x v, nodePorts tri p (some q) x ∧ matched x v ∧ c.allows v := by
  cases tri with
  | false =>
    obtain ⟨o, ho, hp, hq⟩ := h
    exact ⟨_, _, spoke_valid c o p q ho hp hq⟩
  | true =>
    cases c with
    | missing => exact ⟨none, none, h, trivial, trivial⟩
    | red => exact (hred rfl rfl).elim
    | blue d =>
      obtain ⟨t, hc, hd, ht⟩ := h
      exact ⟨some t, some ⟨t.hue, d⟩, ht, ⟨rfl, hd⟩, hc, rfl⟩

/-- Exchanging the two other incident hues leaves a port unchanged. -/
theorem pin_pair_comm (c a b : Hue) : pin c [a, b] = pin c [b, a] := by
  exact (by decide : ∀ (c a b : Hue), pin c [a, b] = pin c [b, a]) c a b

/-- Interchanging the last two exterior ports preserves realizability of a triangle. -/
theorem triangle_swap_last {x y z : Option Port} (h : triangle ![x, y, z]) :
    triangle ![x, z, y] := by
  obtain ⟨c, hrow, hedge⟩ := h
  refine ⟨![c 2, c 1, c 0], ?_, ?_⟩
  · intro i p hp
    fin_cases i
    · exact (hrow 0 p hp).trans (pin_pair_comm _ _ _)
    · exact (hrow 2 p hp).trans (pin_pair_comm _ _ _)
    · exact (hrow 1 p hp).trans (pin_pair_comm _ _ _)
  · intro i
    fin_cases i
    · exact (hedge 2).symm
    · exact (hedge 1).symm
    · exact (hedge 0).symm

set_option maxRecDepth 20000 in
private theorem point_swap : ∀ (p : Port) (x y : Option Port),
    nodePorts false p x y → nodePorts false p y x := by decide

/-- The two child ports at a point or a triangle may be interchanged. -/
theorem nodePorts_swap {tri : Bool} {p : Port} {x y : Option Port}
    (h : nodePorts tri p x y) : nodePorts tri p y x := by
  cases tri
  · exact point_swap p x y h
  · exact triangle_swap_last h

/-- A branch with a single mark has a path of sites between its two
external ends. Its empty path corresponds to a direct marked edge. -/
theorem one_mark_arm (t : Branch) (ht : t.regular) (hm : t.marks = 1) :
    ∃ ss : List Tile, (ss = [] ↔ t = .mark) ∧
      ∀ p r, arm ss p r → ∃ q, link p q ∧ t.eval [r] (some q) := by
  induction t with
  | missing => simp [Branch.marks] at hm
  | red => simp [Branch.marks] at hm
  | mark =>
    refine ⟨[], by simp, fun p r h => ?_⟩
    exact ⟨r, h, r, rfl, rfl⟩
  | node tri l r il ir =>
    obtain ⟨hl, hr, _, htri⟩ := ht
    change l.marks + r.marks = 1 at hm
    by_cases hz : l.marks = 0
    · have h1 : r.marks = 1 := by omega
      obtain ⟨cap, _, hred, hc⟩ := closed_branch_cap l hz
      obtain ⟨ss, _, hs⟩ := ir hr h1
      refine ⟨branchTile tri cap :: ss, by simp, ?_⟩
      intro p z h
      obtain ⟨a, b, hpa, hab, htail⟩ := h
      obtain ⟨x, v, hn, hx, hv⟩ := cap_tile_node tri cap
        (fun ht he => (htri ht).2.2.1 (hred he)) hab
      obtain ⟨q, hbq, he⟩ := hs b z htail
      refine ⟨a, hpa, x, some b, v, some q, nodePorts_swap hn, hx, hbq, ?_, ?_⟩
      · simpa [hz] using hc v hv
      · simpa [hz] using he
    · have h1 : l.marks = 1 := by omega
      have h0 : r.marks = 0 := by omega
      obtain ⟨cap, _, hred, hc⟩ := closed_branch_cap r h0
      obtain ⟨ss, _, hs⟩ := il hl h1
      refine ⟨branchTile tri cap :: ss, by simp, ?_⟩
      intro p z h
      obtain ⟨a, b, hpa, hab, htail⟩ := h
      obtain ⟨x, v, hn, hx, hv⟩ := cap_tile_node tri cap
        (fun ht he => (htri ht).2.2.2 (hred he)) hab
      obtain ⟨q, hbq, he⟩ := hs b z htail
      refine ⟨a, hpa, some b, x, some q, v, hn, hbq, hx, ?_, ?_⟩
      · simpa [h1] using he
      · simpa [h1] using hc v hv

end SubcubicLocallyIrregular.Ports
