import Mathlib

/-!
# Ports, sites and chains

An incidence carries a hue and a count of other edges of that hue at its vertex. Local relations
describe a point or triangle, and links compare opposite incidences. Composing them describes
the ends of an entire arm. See Section 5 of the paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- One of the three edge colours. The two ordinary hues are zero and one, and red is two. -/
abbrev Hue := Fin 3

/-- The second coordinate counts other edges of the same colour at this end. -/
structure Port where
  hue : Hue
  extra : Fin 3
  deriving DecidableEq, Fintype

/-- The port of an incidence of the given hue, counting matching hues among the other incidences
modulo three. -/
def pin (c : Hue) (others : List Hue) : Port := ⟨c, Fin.ofNat 3 (others.count c)⟩

/-- Opposite ports of an edge have equal hues and different counts of other edges of that hue. -/
def link (p q : Port) : Prop := p.hue = q.hue ∧ p.extra ≠ q.extra

/-- A binary relation on the ports at two ends of a chain or tile. -/
abbrev Rel := Port → Port → Prop

/-- The third incidence at an ordinary site may be absent, red or binary with a prescribed remote
count. -/
inductive Site where
  | bare
  | red
  | branch (extra : Fin 3)
  deriving DecidableEq, Fintype

/-- At a red spoke the local multiplicity must differ from three. At a binary branch it must
differ from the prescribed remote multiplicity. A bare site has no third incidence. -/
def third : Site → Option Hue → Hue → Hue → Prop
  | .bare, none, _, _ => True
  | .red, some c, a, b => c = 2 ∧ (pin c [a, b]).extra ≠ 2
  | .branch d, some c, a, b => c ≠ 2 ∧ (pin c [a, b]).extra ≠ d
  | _, _, _, _ => False

/-- The two main ports of a site are realized by a common choice for its optional third colour. -/
def site (s : Site) (p q : Port) : Prop :=
  ∃ o : Option Hue, third s o p.hue q.hue ∧
    p = pin p.hue (q.hue :: o.toList) ∧ q = pin q.hue (p.hue :: o.toList)

/-- Check the port counts and the three internal edges of a specified triangle colouring. -/
def triangleWith (z : Fin 3 → Option Port) (c : Fin 3 → Hue) : Prop :=
  (∀ i p, z i = some p → p = pin p.hue [c (i - 1), c i]) ∧
  ∀ i, (pin (c i) (c (i - 1) :: ((z i).map Port.hue).toList)).extra ≠
    (pin (c i) (c (i + 1) :: ((z (i + 1)).map Port.hue).toList)).extra

/-- Boundary of a triangle, with an optional exterior incidence at each site. -/
def triangle (z : Fin 3 → Option Port) : Prop := ∃ c, triangleWith z c

/-- The three specified ports have their actual hue multiplicities at one cubic vertex. -/
def star (p : Fin 3 → Port) : Prop :=
  ∀ i, p i = pin (p i).hue [(p (i + 1)).hue, (p (i - 1)).hue]

/-- A two-ended piece of an arm, either a single site or a triangle with a third slot. -/
inductive Tile where
  | point (s : Site)
  | triangular (child : Option (Fin 3))
  deriving DecidableEq, Fintype

/-- The feasible pairs of boundary ports at a point or a triangle of the given type. -/
def tile : Tile → Rel
  | .point s => site s
  | .triangular none => fun p q => triangle ![some p, some q, none]
  | .triangular (some d) => fun p q =>
      ∃ t : Port, t.hue ≠ 2 ∧ t.extra ≠ d ∧ triangle ![some p, some q, some t]

/-- The two arguments are the local states at the external ends of the chain.
An empty chain consists of one direct edge. -/
def chain : List Rel → Rel
  | [], p, q => link p q
  | r :: rs, p, q => ∃ a b, link p a ∧ r a b ∧ chain rs b q

/-- The relation on the exterior ports of a word of tiles, including the links between tiles. -/
abbrev arm (ss : List Tile) : Rel := chain (ss.map tile)

/-- Enlarging each local relation preserves all feasible endpoint pairs. -/
theorem chain_mono {rs ts : List Rel}
    (h : List.Forall₂ (fun r t : Rel => ∀ p q, r p q → t p q) rs ts) :
    ∀ p q, chain rs p q → chain ts p q := by
  induction h with
  | nil => exact fun _ _ hlink => hlink
  | cons hr _ ih =>
    intro p q hpq
    obtain ⟨a, b, ha, hb, htail⟩ := hpq
    exact ⟨a, b, ha, hr a b hb, ih b q htail⟩

end SubcubicLocallyIrregular.Ports
