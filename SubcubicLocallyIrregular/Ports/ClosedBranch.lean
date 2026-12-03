import SubcubicLocallyIrregular.Ports.BranchModel

/-!
# Responses of unmarked branches

Starting from missing incidences and red spokes, combine the two child responses at each node. A
closed branch thus offers a boundary constraint independently of its depth. See Section 6 of the
paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- An unmarked branch is represented by an absent slot, a red spoke, or
one attainable parent multiplicity in both ordinary colours. -/
theorem closed_branch_cap (t : Branch) (h : t.marks = 0) :
    ∃ a : Cap, (a = .missing → t = .missing) ∧ (a = .red → t = .red) ∧
      ∀ o, a.allows o → t.eval [] o := by
  induction t with
  | missing =>
    refine ⟨.missing, fun _ => rfl, by simp, ?_⟩
    intro o ho
    cases o <;> simp_all [Cap.allows, Branch.eval]
  | red =>
    refine ⟨.red, by simp, fun _ => rfl, ?_⟩
    rintro (_ | ⟨c, d⟩) ho
    · exact False.elim ho
    · obtain ⟨rfl, rfl⟩ := ho
      exact ⟨rfl, rfl⟩
  | mark => simp [Branch.marks] at h
  | node tri l r il ir =>
    obtain ⟨hl, hr⟩ := Nat.add_eq_zero_iff.mp h
    obtain ⟨a, _, _, ha⟩ := il hl
    obtain ⟨b, _, _, hb⟩ := ir hr
    obtain ⟨d, hd⟩ := caps_at_node tri a b
    refine ⟨.blue d, by simp, by simp, ?_⟩
    rintro (_ | ⟨c, e⟩) ho
    · exact False.elim ho
    · obtain ⟨hc, rfl⟩ := ho
      obtain ⟨x, y, u, v, hn, hxu, hyv, hu, hv⟩ := hd c hc
      exact ⟨x, y, u, v, hn, hxu, hyv, by simpa using ha u hu, by simpa using hb v hv⟩

end SubcubicLocallyIrregular.Ports
