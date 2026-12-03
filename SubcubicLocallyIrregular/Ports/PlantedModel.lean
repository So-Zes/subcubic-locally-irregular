import SubcubicLocallyIrregular.Ports.BranchModel

/-!
# Rooted branches with vertex names

Record the entry of a point or triangle and both of its children. The resulting lists of
neighbours and exterior contacts identify the abstract ports with the original graph. See
Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A rooted outline keeps the names of the original vertices and the
outside stars. Each triangle is entered at its first vertex. -/
inductive Planted (V : Type*) where
  | empty
  | outside (v : V)
  | point (v : V) (left right : Planted V)
  | triangle (v a b : V) (left right : Planted V)

/-- The first vertex met on entering a branch, if there is one. -/
def Planted.first {V : Type*} : Planted V → Option V
  | .empty => none
  | .outside v | .point v _ _ | .triangle v _ _ _ _ => some v

/-- Forget the vertex names, recording a mark for each exterior occurrence of the chosen centre.
-/
def Planted.shape {V : Type*} [DecidableEq V] (w : V) : Planted V → Ports.Branch
  | .empty => .missing
  | .outside v => if v = w then .mark else .red
  | .point _ l r => .node false (l.shape w) (r.shape w)
  | .triangle _ _ _ l r => .node true (l.shape w) (r.shape w)

/-- The complete neighbour row at each represented vertex, in traversal order. -/
def Planted.rosters {V : Type*} : Planted V → V → List (V × List V)
  | .empty, _ | .outside _, _ => []
  | .point v l r, parent =>
      (v, parent :: (l.first.toList ++ r.first.toList)) :: (l.rosters v ++ r.rosters v)
  | .triangle v a b l r, parent =>
      (v, [parent, a, b]) :: (a, v :: b :: l.first.toList) :: (b, v :: a :: r.first.toList) ::
        (l.rosters a ++ r.rosters b)

/-- List the edges to exterior leaves in traversal order. At a point or triangle only the
outgoing slots can produce such a contact. -/
def Planted.contacts {V : Type*} : Planted V → V → List (V × V)
  | .empty, _ => []
  | .outside z, v => [(v, z)]
  | .point v l r, _ => l.contacts v ++ r.contacts v
  | .triangle _ a b l r, _ => l.contacts a ++ r.contacts b

end SubcubicLocallyIrregular
