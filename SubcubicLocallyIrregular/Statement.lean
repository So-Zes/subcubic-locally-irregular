import Mathlib

/-!
# Locally irregular edge-colourings: definitions

A graph is *locally irregular* if adjacent vertices always have different degrees. A *locally
irregular edge-colouring* of `G` is a (not necessarily proper) colouring of the edges of `G` in
which every colour class is a locally irregular graph. `G` is *decomposable* if it has such a
colouring with some finite number of colours.

The main theorem, `SubcubicLocallyIrregular.exists_three_coloring` in
`SubcubicLocallyIrregular/Main.lean`, says that every decomposable graph of maximum degree at most
three has a locally irregular edge-colouring with three colours.
-/

namespace SubcubicLocallyIrregular

open Classical

variable {V : Type*} [Fintype V]

/-- A graph is locally irregular if no two adjacent vertices have the same degree. -/
def IsLocallyIrregular (H : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, H.Adj u v → H.degree u ≠ H.degree v

/-- The spanning subgraph of `G` formed by the edges of colour `i`. -/
def colorClass (G : SimpleGraph V) {κ : Type*} (c : G.edgeSet → κ) (i : κ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = i

/-- Every colour class is locally irregular. The colouring need not be proper. -/
def IsLocallyIrregularEdgeColoring (G : SimpleGraph V) {κ : Type*} (c : G.edgeSet → κ) : Prop :=
  ∀ i : κ, IsLocallyIrregular (colorClass G c i)

/-- `G` has a locally irregular edge-colouring with some finite number of colours. -/
def IsDecomposable (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (c : G.edgeSet → Fin k), IsLocallyIrregularEdgeColoring G c

omit [Fintype V] in
/-- The colour class consists exactly of the edges of `G` with the given colour. -/
theorem colorClass_adj (G : SimpleGraph V) {κ : Type*} (c : G.edgeSet → κ) (i : κ) (u v : V) :
    (colorClass G c i).Adj u v ↔ ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = i := by
  rw [colorClass, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | ⟨h, hc⟩⟩
    · exact h
    · refine ⟨h.symm, ?_⟩
      rw [← hc]
      exact congrArg c (Subtype.ext Sym2.eq_swap)
  · rintro ⟨h, hc⟩
    exact ⟨h.ne, Or.inl ⟨h, hc⟩⟩

end SubcubicLocallyIrregular
