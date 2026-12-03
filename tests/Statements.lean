import SubcubicLocallyIrregular
import Lean.Util.CollectAxioms

/-!
# Checking the two formulations

Section 8 of the paper relates the theorem on numbered vertices to the theorem on actual
edges. State each in terms of neighbour counts and check the axioms of both proofs and
the public theorem.
-/

namespace SubcubicLocallyIrregular.Tests

open Classical

/-- On each edge, the two endpoints have different numbers of neighbours in its colour. -/
private def separatesPairs {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin k) : Prop :=
  ∀ u v, G.Adj u v →
    (Finset.univ.filter fun w => G.Adj u w ∧ c s(u, w) = c s(u, v)).card ≠
      (Finset.univ.filter fun w => G.Adj v w ∧ c s(v, w) = c s(u, v)).card

/-- The numbered-vertex theorem with degrees counted directly from adjacency. -/
theorem fin_form (n : ℕ) (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (Finset.univ.filter fun w => G.Adj v w).card ≤ 3)
    (hG : ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k), separatesPairs G c) :
    ∃ c : Sym2 (Fin n) → Fin 3, separatesPairs G c :=
  targetProp n G hdeg hG

/-- The number of neighbours joined to a given vertex by an edge of the specified colour. -/
private noncomputable def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (c : G.edgeSet → Fin k) (i : Fin k) (v : V) : ℕ :=
  (Finset.univ.filter fun w => ∃ h : G.Adj v w, c ⟨s(v, w), h⟩ = i).card

/-- The theorem on an arbitrary finite vertex type, using counts at the ends of each edge. -/
theorem plain_form {V : Type*} [Fintype V] (G : SimpleGraph V) (hdeg : ∀ v, G.degree v ≤ 3)
    (hG : ∃ (k : ℕ) (c : G.edgeSet → Fin k), ∀ u v (h : G.Adj u v),
      edgeCount G c (c ⟨s(u, v), h⟩) u ≠ edgeCount G c (c ⟨s(u, v), h⟩) v) :
    ∃ c : G.edgeSet → Fin 3, ∀ u v (h : G.Adj u v),
      edgeCount G c (c ⟨s(u, v), h⟩) u ≠ edgeCount G c (c ⟨s(u, v), h⟩) v := by
  have degree_eq {k : ℕ} (c : G.edgeSet → Fin k) (i : Fin k) (v : V) :
      (colorClass G c i).degree v = edgeCount G c i v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, edgeCount]
    congr 1
    ext w
    simp [colorClass_adj]
  obtain ⟨k, c, hc⟩ := hG
  have hdec : IsDecomposable G := by
    refine ⟨k, c, fun i u v huv => ?_⟩
    obtain ⟨h, hi⟩ := (colorClass_adj G c i u v).1 huv
    simpa only [degree_eq, hi] using hc u v h
  obtain ⟨d, hd⟩ := exists_three_coloring G
    (SimpleGraph.maxDegree_le_of_forall_degree_le G 3 (fun v => by convert hdeg v)) hdec
  refine ⟨d, fun u v h => ?_⟩
  have huv := (colorClass_adj G d _ u v).2 ⟨h, rfl⟩
  simpa only [degree_eq] using hd (d ⟨s(u, v), h⟩) huv

run_cmd
  let expected := #[``propext, ``Classical.choice, ``Quot.sound].qsort Lean.Name.lt
  for decl in [``fin_form, ``plain_form, ``exists_three_coloring] do
    let actual := (← Lean.collectAxioms decl).qsort Lean.Name.lt
    unless actual == expected do
      throwError "{decl} uses {actual.toList}, expected {expected.toList}"

set_option pp.fullNames true
#print axioms fin_form
#print axioms plain_form
#print axioms exists_three_coloring

end SubcubicLocallyIrregular.Tests
