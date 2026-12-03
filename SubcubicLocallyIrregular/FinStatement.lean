import Mathlib

/-!
# The finite combinatorial statement

Count degrees by filtering the vertices of a graph on `Fin n`. A separating colouring assigns
hues to unordered pairs and compares the two counts on each edge. These definitions are the
interface for the combinatorial proof. Section 8 of the paper relates them to Definition 1.1.
-/

namespace SubcubicLocallyIrregular

open Classical in
/-- The number of neighbours of `v` in `G`. -/
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w).card

open Classical in
/-- The number of edges of `G` at `v` that have colour `i`. A colouring assigns a colour to every
unordered pair; only its values on edges of `G` matter. -/
noncomputable def colorDeg {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin k)
    (i : Fin k) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w ∧ c s(v, w) = i).card

/-- For every edge `uv`, the two ends have different degrees in the colour of `uv`. Edges of the
same colour may share an end. -/
def Separates {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin k) : Prop :=
  ∀ u v : Fin n, G.Adj u v → colorDeg G c (c s(u, v)) u ≠ colorDeg G c (c s(u, v)) v

/-- `G` has a separating colouring with at most `k` colours. -/
def SeparableWith {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Sym2 (Fin n) → Fin k, Separates G c

/-- Every finite simple graph with all degrees at most three that has a separating colouring with
some number of colours has one with three colours. -/
def TargetProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, deg G v ≤ 3) →
    (∃ k : ℕ, SeparableWith G k) → SeparableWith G 3

end SubcubicLocallyIrregular
