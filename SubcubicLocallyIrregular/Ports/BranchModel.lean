import SubcubicLocallyIrregular.Certificates.PortArithmetic
import SubcubicLocallyIrregular.Certificates.CapData

/-!
# Responses at a point or a triangle

A closed child offers an absent port, a red port or either ordinary hue at one multiplicity. For
every ordered pair of these constraints the node tables realize a common parent count in both
ordinary hues. See Section 6 of the paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- A missing incidence, a spoke from a red star, or a binary branch offering both ordinary
hues at the same remote multiplicity. The binary case stores that multiplicity minus one. -/
inductive Cap where
  | missing
  | red
  | blue (extra : Fin 3)
  deriving DecidableEq, Fintype

/-- The remote port is absent, a cubic red incidence, or an ordinary hue with the specified extra
count, according to the child constraint. -/
def Cap.allows : Cap → Option Port → Prop
  | .missing, none => True
  | .red, some p => p.hue = 2 ∧ p.extra = 2
  | .blue d, some p => p.hue ≠ 2 ∧ p.extra = d
  | _, _ => False

/-- Two optional ports are both absent or are present and link across an edge. -/
def matched : Option Port → Option Port → Prop
  | none, none => True
  | some p, some q => link p q
  | _, _ => False

/-- The parent incidence and any present child incidences meet at one vertex or lie at
distinct vertices of a triangle. -/
def nodePorts (tri : Bool) (p : Port) (x y : Option Port) : Prop :=
  if tri then triangle ![some p, x, y] else
    p = pin p.hue (((x.map Port.hue).toList) ++ (y.map Port.hue).toList) ∧
    (∀ a, x = some a → a = pin a.hue (p.hue :: (y.map Port.hue).toList)) ∧
    ∀ b, y = some b → b = pin b.hue (p.hue :: (x.map Port.hue).toList)

instance (a : Cap) (o : Option Port) : Decidable (a.allows o) := by
  cases a <;> cases o <;> unfold Cap.allows <;> infer_instance

instance (a b : Option Port) : Decidable (matched a b) := by
  cases a <;> cases b <;> unfold matched <;> infer_instance

instance (tri : Bool) (p : Port) (x y : Option Port) : Decidable (nodePorts tri p x y) := by
  unfold nodePorts
  split <;> infer_instance

/-- A rooted tree of points and triangles with absent, red or marked leaves. -/
inductive Branch where
  | missing
  | red
  | mark
  | node (tri : Bool) (left right : Branch)
  deriving DecidableEq

/-- The number of marked leaves in the branch. -/
def Branch.marks : Branch → ℕ
  | .mark => 1
  | .node _ l r => l.marks + r.marks
  | _ => 0

/-- No node has two immediate marked children, and triangles have neither a directly marked child
nor a red child. -/
def Branch.regular : Branch → Prop
  | .node tri l r => l.regular ∧ r.regular ∧ ¬(l = .mark ∧ r = .mark) ∧
      (tri = true → l ≠ .mark ∧ r ≠ .mark ∧ l ≠ .red ∧ r ≠ .red)
  | _ => True

/-- Marked exterior states are listed in left-to-right leaf order. Each node
chooses its local states and matches them with the two child responses. -/
def Branch.eval : Branch → List Port → Option Port → Prop
  | .missing, bs, o => bs = [] ∧ o = none
  | .red, bs, o => bs = [] ∧ o = some ⟨2, 2⟩
  | .mark, bs, o => ∃ a, bs = [a] ∧ o = some a
  | .node _ _ _, _, none => False
  | .node tri l r, bs, some p => ∃ x y u v,
      nodePorts tri p x y ∧ matched x u ∧ matched y v ∧
      l.eval (bs.take l.marks) u ∧ r.eval (bs.drop l.marks) v

/-- Index the absent and red constraints followed by the three ordinary boundary counts. -/
private def capCode : Cap → Nat
  | .missing => 0
  | .red => 1
  | .blue d => 2 + d.val

/-- Index the ordered child constraints at a point or triangle. -/
private def capIndex (tri : Bool) (l r : Cap) : Nat :=
  (if tri then 25 else 0) + 5 * capCode l + capCode r

/-- The common extra count promised to both ordinary parent hues in this cell. -/
private def capDegree (tri : Bool) (l r : Cap) : Fin 3 :=
  Fin.ofNat 3 CapCertificate.degree[capIndex tri l r]!

/-- The encoded child ports on the near and far sides for this choice of parent hue. -/
private def capRow (tri : Bool) (l r : Cap) (c : Hue) : Nat :=
  CapCertificate.states[2 * capIndex tri l r + c.val]!

/-- Decode an optional port from one of the four decimal positions of a response row. -/
private def capSlot (row i : Nat) : Option Port :=
  let digit := row / 10 ^ i % 10
  if digit = 0 then none else some (portOfIndex (digit - 1))

/-- Decode the three interior edge hues witnessing a triangular node response. -/
private def capEdges (l r : Cap) (c : Hue) (i : Fin 3) : Hue :=
  let code := CapCertificate.triangleEdges[2 * (5 * capCode l + capCode r) + c.val]!
  Fin.ofNat 3 (code / 3 ^ i.val)

/-- Verify the claimed ports using the interior hues for a triangle or the ordinary point
equations. -/
private def checkedNode (tri : Bool) (p : Port) (x y : Option Port) (edges : Fin 3 → Hue) : Prop :=
  if tri then triangleWith ![some p, x, y] edges else nodePorts false p x y

private instance (tri : Bool) (p : Port) (x y : Option Port) (edges : Fin 3 → Hue) :
    Decidable (checkedNode tri p x y edges) := by
  unfold checkedNode
  split <;> infer_instance

/-- The two pairs of child ports both link and obey their constraints, while the parent has the
prescribed extra count. -/
private def capCell (tri : Bool) (l r : Cap) (c : Hue) : Prop :=
  let row := capRow tri l r c
  checkedNode tri ⟨c, capDegree tri l r⟩ (capSlot row 0) (capSlot row 1) (capEdges l r c) ∧
    matched (capSlot row 0) (capSlot row 2) ∧ matched (capSlot row 1) (capSlot row 3) ∧
    l.allows (capSlot row 2) ∧ r.allows (capSlot row 3)

private instance (tri : Bool) (l r : Cap) (c : Hue) : Decidable (capCell tri l r c) := by
  unfold capCell
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem cap_cells : ∀ (tri : Bool) (l r : Cap) (c : Hue), c ≠ 2 → capCell tri l r c := by
  decide

/-- Two unmarked children always offer the parent a common multiplicity in
both ordinary colours. -/
theorem caps_at_node (tri : Bool) (l r : Cap) :
    ∃ d : Fin 3, ∀ c : Hue, c ≠ 2 → ∃ x y u v,
      nodePorts tri ⟨c, d⟩ x y ∧ matched x u ∧ matched y v ∧ l.allows u ∧ r.allows v := by
  refine ⟨capDegree tri l r, fun c hc => ?_⟩
  let row := capRow tri l r c
  obtain ⟨hn, ht⟩ := cap_cells tri l r c hc
  refine ⟨capSlot row 0, capSlot row 1, capSlot row 2, capSlot row 3, ?_, ht⟩
  cases tri with
  | false => exact hn
  | true => exact ⟨capEdges l r c, hn⟩

end SubcubicLocallyIrregular.Ports
