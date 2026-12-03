import SubcubicLocallyIrregular.Certificates.PortArithmetic
import SubcubicLocallyIrregular.Certificates.CycleBases

/-!
# Two-colouring a cycle with a pendant edge

Four relations repeat as bare sites are prepended. Closing at the site incident with the pendant
edge supplies the required binary colouring for every cycle length. See Section 6 of the paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- The cycle edges and its one pendant edge can all use binary colours. -/
def PendantLaw : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ p q, site (.branch 0) p q ∧ p.hue ≠ 2 ∧ q.hue ≠ 2 ∧
    chain (List.replicate n (fun a b => site .bare a b ∧ a.hue ≠ 2 ∧ b.hue ≠ 2)) q p

/-- A bare site whose two ports use the two ordinary hues. -/
private def binarySite (p q : Port) : Prop := site .bare p q ∧ p.hue ≠ 2 ∧ q.hue ≠ 2

private instance (p q : Port) : Decidable (binarySite p q) := by
  unfold binarySite
  infer_instance

/-- One of the four repeating binary chain relations after the first bare site. -/
private def power (i : Fin 4) : Nat := CycleCertificate.binaryPowers[i.val + 1]!

/-- The pair of ports closing a binary chain of the indicated residue class. -/
private def ends (i : Fin 4) : Port × Port :=
  let code := CycleCertificate.binaryEnds[i.val]!
  (portOfIndex (code % 9), portOfIndex (code / 9))

private theorem binary_direct : ∀ p q : Port,
    member CycleCertificate.binaryPowers[0]! p q → link p q := by decide

private theorem binary_incoming : ∀ p q : Port,
    member CycleCertificate.binaryIncoming[0]! p q → ∃ a, link p a ∧ binarySite a q := by decide

private theorem binary_prepend {m tail : Nat}
    (h : productCheck m CycleCertificate.binaryIncoming[0]! tail = true)
    {rs : List Rel} (ht : ∀ p q, member tail p q → chain rs p q) :
    ∀ p q, member m p q → chain (binarySite :: rs) p q := by
  intro p q hm
  obtain ⟨b, hpb, hbq⟩ := productCheck_sound h hm
  obtain ⟨a, ha, hab⟩ := binary_incoming p b hpb
  exact ⟨a, b, ha, hab, ht b q hbq⟩

private theorem powers_realize (n : Nat) : ∃ i : Fin 4, ∀ p q,
    member (power i) p q → chain (List.replicate (n + 1) binarySite) p q := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    exact binary_prepend (tail := CycleCertificate.binaryPowers[0]!) (rs := [])
      (by decide) binary_direct
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    have step : ∀ j : Fin 4,
        productCheck (power (j + 1)) CycleCertificate.binaryIncoming[0]! (power j) = true := by decide
    exact ⟨i + 1, binary_prepend (step i) hi⟩

/-- Every cycle of length at least three with one pendant edge has a separating colouring using
the two ordinary hues. -/
theorem pendant_cycle_tables : PendantLaw := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨i, hi⟩ := powers_realize n
    have close : ∀ j : Fin 4,
        site (.branch 0) (ends j).1 (ends j).2 ∧
        (ends j).1.hue ≠ 2 ∧ (ends j).2.hue ≠ 2 ∧ member (power j) (ends j).2 (ends j).1 := by
      decide
    obtain ⟨hs, hp, hq, hm⟩ := close i
    exact ⟨(ends i).1, (ends i).2, hs, hp, hq, hi _ _ hm⟩

end SubcubicLocallyIrregular.Ports
