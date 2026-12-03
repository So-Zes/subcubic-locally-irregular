import SubcubicLocallyIrregular.Ports.PortModel

/-!
# Reading linked states around a cycle

A chain from the end of a distinguished site back to its start gives two local ports at each
numbered position, including the closing link back to the first site. See Section 6 of the
paper.
-/

namespace SubcubicLocallyIrregular.Ports

private theorem open_chain_rows {n : Nat} (s : Fin n → Rel) {p q : Port}
    (h : chain (List.ofFn s) p q) : ∃ a b : Fin n → Port,
      (∀ i, s i (a i) (b i)) ∧ ∀ j : Fin (n + 1), link (Fin.cons (α := fun _ => Port) p b j) (Fin.snoc (α := fun _ => Port) a q j) := by
  induction n generalizing p with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => ?_⟩
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    exact h
  | succ n ih =>
    rw [List.ofFn_succ] at h
    obtain ⟨u, v, hpu, huv, htail⟩ := h
    obtain ⟨a, b, hab, hlinks⟩ := ih (fun i => s i.succ) htail
    refine ⟨Fin.cons u a, Fin.cons v b, ?_, fun j => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact huv
      | succ i => exact hab i
    · rw [← Fin.cons_snoc_eq_snoc_cons]
      cases j using Fin.cases with
      | zero => exact hpu
      | succ j => exact hlinks j

/-- Read the witnesses of a closed chain in cyclic order, including the
link from the last site back to the distinguished first site. -/
theorem ring_rows {n : ℕ} (s : Fin (n + 1) → Rel) {p q : Port}
    (h0 : s 0 p q) (h : chain (List.ofFn fun i : Fin n => s i.succ) q p) :
    ∃ a b : Fin (n + 1) → Port, a 0 = p ∧ b 0 = q ∧
      (∀ i, s i (a i) (b i)) ∧ ∀ i, link (b i) (a (i + 1)) := by
  obtain ⟨a, b, hab, hl⟩ := open_chain_rows (fun i : Fin n => s i.succ) h
  refine ⟨Fin.cons (α := fun _ => Port) p a, Fin.cons (α := fun _ => Port) q b, rfl, rfl, ?_, fun j => ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => exact hab i
  · have hnext : Fin.snoc (α := fun _ => Port) a p j = Fin.cons (α := fun _ => Port) p a (j + 1) := by
      cases j using Fin.lastCases with
      | last => simp
      | cast j => simp [Fin.coeSucc_eq_succ]
    rw [← hnext]
    exact hl j

end SubcubicLocallyIrregular.Ports
