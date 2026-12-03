import SubcubicLocallyIrregular.Certificates.PortArithmetic
import SubcubicLocallyIrregular.Certificates.CycleBases
import SubcubicLocallyIrregular.Certificates.ArmPacked

/-!
# Closing a cycle with a binary branch

Three ordinary sites seed a family of 114 relations closed under prepending another site. Each
representative closes at the distinguished binary branch. Separate witnesses handle the eligible
triangles. See Section 6 of the paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- A cycle with a binary branch can be closed for every list of branch
multiplicities in the indicated length and triangle cases. -/
def CycleLaw : Prop :=
  ∀ (d : Fin 3) (ss : List Site), 2 ≤ ss.length →
    (3 ≤ ss.length ∨ d ≠ 1 ∨ Site.red ∈ ss) →
    ∃ p q, site (.branch d) p q ∧ chain (ss.map site) q p

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

/-- Read one base-three hue digit from a cycle colouring. -/
private def cycleDigit (code place : Nat) : Hue := Fin.ofNat 3 (code / 3 ^ place)

/-- The encoded triangle colouring for a distinguished binary site and two other sites. -/
private def smallCode (d : Fin 3) (s t : Site) :=
  ArmPacked.triangleCircle[25 * siteCode (.branch d) + 5 * siteCode s + siteCode t]! - 1

/-- Recover the left and right ports at a vertex of the encoded triangle. -/
private def cycleSides (code : Nat) (sites : Fin 3 → Site) (i : Fin 3) : Port × Port :=
  let left := cycleDigit code (i - 1 : Fin 3).val
  let right := cycleDigit code i.val
  let outer := if sites i = .bare then [] else [cycleDigit code (3 + i.val)]
  (pin left (right :: outer), pin right (left :: outer))

/-- The ports of the chosen witness for a triangle with a distinguished binary site. -/
private def smallSides (d : Fin 3) (s t : Site) :=
  cycleSides (smallCode d s t) ![.branch d, s, t]

private theorem small_valid : ∀ (d : Fin 3) (s t : Site), (d ≠ 1 ∨ s = .red ∨ t = .red) →
    ∀ i : Fin 3, site (![.branch d, s, t] i) (smallSides d s t i).1 (smallSides d s t i).2 ∧
      link (smallSides d s t i).2 (smallSides d s t (i + 1)).1 := by decide

/-- End relation for the chain containing this single ordinary site. -/
private def oneMask (s : Site) : Nat := CycleCertificate.oneSite[siteCode s]!

/-- End relation for the chain containing these two ordinary sites, in order. -/
private def twoMask (s t : Site) : Nat := CycleCertificate.twoSites[5 * siteCode s + siteCode t]!

/-- The representative end relation with the given long-chain index. -/
private def longMask (i : Fin 114) : Nat := ArmPacked.long[i.val]!

/-- Index of a relation contained in the chain of these initial three sites. -/
private def seedIndex (a b c : Site) : Fin 114 :=
  Fin.ofNat 114 ArmPacked.longSeed[25 * siteCode a + 5 * siteCode b + siteCode c]!

/-- Index of a contained long relation after prepending one site. -/
private def nextIndex (a : Site) (i : Fin 114) : Fin 114 :=
  Fin.ofNat 114 ArmPacked.longPrepend[114 * siteCode a + i.val]!

private theorem direct_valid : ∀ p q, member ArmPacked.direct[0]! p q → link p q := by decide

private theorem one_product : ∀ s, productCheck (oneMask s) (pointIncoming s)
    ArmPacked.direct[0]! = true := by decide

private theorem two_product : ∀ s t, productCheck (twoMask s t) (pointIncoming s)
    (oneMask t) = true := by decide

private theorem seed_product : ∀ a b c, productCheck (longMask (seedIndex a b c))
    (pointIncoming a) (twoMask b c) = true := by decide

private theorem cycle_chunks {n : ℕ} [NeZero n] {P : Fin n → Prop}
    (h : ∀ b : Fin ((n + 7) / 8), ∀ r : Fin 8, P (Fin.ofNat n (8 * b.val + r.val))) :
    ∀ i, P i := by
  intro i
  let b : Fin ((n + 7) / 8) := ⟨i.val / 8, by
    have hi := i.isLt
    omega⟩
  let r : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have e : Fin.ofNat n (8 * b.val + r.val) = i := by
    apply Fin.ext
    change (8 * (i.val / 8) + i.val % 8) % n = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  simpa only [e] using h b r

private theorem long_product : ∀ a i, productCheck (longMask (nextIndex a i))
    (pointIncoming a) (longMask i) = true := by
  intro a
  fin_cases a <;> apply cycle_chunks <;> intro b <;> fin_cases b <;> decide +kernel

private theorem prepend_site {s : Site} {m tail : Nat} {ss : List Site}
    (h : productCheck m (pointIncoming s) tail = true)
    (ht : ∀ p q, member tail p q → chain (ss.map site) p q) :
    ∀ p q, member m p q → chain ((s :: ss).map site) p q := by
  intro p q hm
  obtain ⟨b, hb, htail⟩ := productCheck_sound h hm
  obtain ⟨a, ha, hs⟩ := pointIncoming_sound s p b hb
  exact ⟨a, b, ha, hs, ht b q htail⟩

private theorem long_chains (a b c : Site) (ss : List Site) : ∃ i : Fin 114,
    ∀ p q, member (longMask i) p q → chain ((a :: b :: c :: ss).map site) p q := by
  induction ss generalizing a b c with
  | nil =>
    exact ⟨seedIndex a b c, prepend_site (seed_product a b c) <|
      prepend_site (two_product b c) <| prepend_site (ss := []) (one_product c) direct_valid⟩
  | cons t ts ih =>
    obtain ⟨i, hi⟩ := ih b c t
    exact ⟨nextIndex a i, prepend_site (long_product a i) hi⟩

/-- The two ports closing a long representative at a distinguished binary site. -/
private def longEnds (i : Fin 114) (d : Fin 3) : Port × Port :=
  let code := ArmPacked.longCircle[3 * i.val + d.val]!
  let a := cycleDigit code 0
  let b := cycleDigit code 1
  let c := cycleDigit code 2
  (pin a [b, c], pin b [a, c])

private theorem long_closes : ∀ (i : Fin 114) (d : Fin 3),
    site (.branch d) (longEnds i d).1 (longEnds i d).2 ∧
      member (longMask i) (longEnds i d).2 (longEnds i d).1 := by
  apply cycle_chunks
  intro b
  fin_cases b <;> decide +kernel

/-- Every cycle of length at least four with a distinguished binary site closes, as does a
triangle if its remote multiplicity differs from two or another site is red. -/
theorem cycle_tables : CycleLaw := by
  intro d ss hlen hclose
  rcases ss with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have ok : d ≠ 1 ∨ a = .red ∨ b = .red := by
      simpa [eq_comm] using hclose
    have valid := small_valid d a b ok
    exact ⟨(smallSides d a b 0).1, (smallSides d a b 0).2, (valid 0).1,
      _, _, (valid 0).2, (valid 1).1, _, _, (valid 1).2, (valid 2).1, (valid 2).2⟩
  · obtain ⟨i, hi⟩ := long_chains a b c tail
    obtain ⟨hs, hm⟩ := long_closes i d
    exact ⟨_, _, hs, hi _ _ hm⟩

end SubcubicLocallyIrregular.Ports
