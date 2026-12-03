import SubcubicLocallyIrregular.Decomposition.RootTree

/-!
# Consistent choices away from a root

Once the root has a state, select compatible child states recursively along the parent relation.
Distance from the root gives the recursion parameter. See Section 5 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A nonroot vertex whose predecessor is the specified parent. -/
def TreeParents.Child {V : Type*} {Q : SimpleGraph V} {r : V} (P : TreeParents Q r)
    (v w : V) : Prop := w ≠ r ∧ P.parent w = v

/-- Select states away from the root, following the unique predecessor. -/
theorem tree_choices {V : Type*} {Q : SimpleGraph V} {r : V} (P : TreeParents Q r)
    {A : V → Type*} (a : A r) (step : ∀ v, v ≠ r → A (P.parent v) → A v) :
    ∃ f : ∀ v, A v, f r = a ∧ ∀ v (hv : v ≠ r), f v = step v hv (f (P.parent v)) := by
  classical
  let wf := (measure (Q.dist r)).wf
  let make (v : V) (rec : ∀ w, Q.dist r w < Q.dist r v → A w) : A v :=
    if h : v = r then h.symm ▸ a else
      step v h (rec (P.parent v) (by have hd := (P.step h).2; omega))
  let f := wf.fix make
  have unfold_at (v : V) : f v = make v (fun w _ => f w) := wf.fix_eq make v
  refine ⟨f, ?_, ?_⟩
  · rw [unfold_at]
    simp [make]
  · intro v hv
    rw [unfold_at v]
    simp only [make, dite_eq_right hv]

end SubcubicLocallyIrregular
