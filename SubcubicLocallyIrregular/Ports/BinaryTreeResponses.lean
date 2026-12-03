import SubcubicLocallyIrregular.Ports.TreeChoices
import SubcubicLocallyIrregular.Ports.PortModel

/-!
# Passing binary responses along a tree

Choose the available parent count at each nonroot vertex from its children's responses. Starting
at the root, choose actual states whose opposite ports link along every edge. See Section 5 of
the paper.
-/

namespace SubcubicLocallyIrregular

/-- First propagate achievable multiplicities toward the root, then select
ordinary colours away from it. Each state controls all ports at one bag. -/
theorem binary_tree_responses {V : Type*} [Finite V] {Q : SimpleGraph V} {r : V}
    (P : TreeParents Q r) {A : V → Type*} (view : ∀ v, A v → V → Ports.Port)
    (hroot : ∀ d : {w // P.Child r w} → Fin 3, ∃ a : A r,
      ∀ w : {w // P.Child r w}, (view r a w.val).hue ≠ 2 ∧ (view r a w.val).extra ≠ d w)
    (hpush : ∀ v, v ≠ r → ∀ d : {w // P.Child v w} → Fin 3, ∃ e : Fin 3,
      ∀ c : Ports.Hue, c ≠ 2 → ∃ a : A v, view v a (P.parent v) = ⟨c, e⟩ ∧
        ∀ w : {w // P.Child v w}, (view v a w.val).hue ≠ 2 ∧ (view v a w.val).extra ≠ d w) :
    ∃ f : ∀ v, A v, ∀ u v, Q.Adj u v → Ports.link (view u (f u) v) (view v (f v) u) := by
  classical
  let := Fintype.ofFinite V
  let bound := Finset.univ.sup (Q.dist r)
  let level (v : V) := bound - Q.dist r v
  have below (v : V) (w : {w // P.Child v w}) : level w < level v := by
    have hd := (P.step w.property.1).2
    rw [w.property.2] at hd
    have hb : Q.dist r w ≤ bound := Finset.le_sup (Finset.mem_univ w.val)
    unfold level
    omega
  let wf := (measure level).wf
  let chooseCap (v : V) (rec : ∀ w, level w < level v → Fin 3) : Fin 3 :=
    if hv : v = r then 0 else (hpush v hv (fun w => rec w (below v w))).choose
  let cap := wf.fix chooseCap
  have cap_eq (v : V) (hv : v ≠ r) :
      cap v = (hpush v hv (fun w => cap w)).choose := by
    have ex : cap v = chooseCap v (fun w _ => cap w) := wf.fix_eq chooseCap v
    simpa only [chooseCap, dite_eq_right hv] using ex
  let S (v : V) := {a : A v // ∀ w : {w // P.Child v w},
    (view v a w.val).hue ≠ 2 ∧ (view v a w.val).extra ≠ cap w}
  obtain ⟨a, ha⟩ := hroot (fun w => cap w)
  have pick (v : V) (hv : v ≠ r) (s : S (P.parent v)) :
      ∃ t : S v, Ports.link (view (P.parent v) s.val v) (view v t.val (P.parent v)) := by
    let p := view (P.parent v) s.val v
    have hp : p.hue ≠ 2 ∧ p.extra ≠ cap v := s.property ⟨v, hv, rfl⟩
    obtain ⟨b, hb, hchild⟩ := (hpush v hv (fun w => cap w)).choose_spec p.hue hp.1
    rw [← cap_eq v hv] at hb
    exact ⟨⟨b, hchild⟩, by change Ports.link p _; rw [hb]; exact ⟨rfl, hp.2⟩⟩
  obtain ⟨f, _, hf⟩ := tree_choices P (A := S) ⟨a, ha⟩
    (fun v hv s => (pick v hv s).choose)
  have up (v : V) (hv : v ≠ r) :
      Ports.link (view (P.parent v) (f (P.parent v)).val v) (view v (f v).val (P.parent v)) := by
    have h := (pick v hv (f (P.parent v))).choose_spec
    rw [← hf v hv] at h
    exact h
  refine ⟨fun v => (f v).val, fun u v huv => ?_⟩
  rcases P.orient huv with h | h
  · have hu : u ≠ r := by
      rintro rfl
      exact huv.ne (P.root.symm.trans h)
    have hh := up u hu
    rw [h] at hh
    exact ⟨hh.1.symm, hh.2.symm⟩
  · have hv : v ≠ r := by
      rintro rfl
      exact huv.ne (h.symm.trans P.root)
    subst u
    exact up v hv

end SubcubicLocallyIrregular
