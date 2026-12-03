import SubcubicLocallyIrregular.Ports.PortModel
import SubcubicLocallyIrregular.Certificates.ArmData

/-!
# Boolean matrices for port relations

Encode the nine-port relations in bits. Rowwise inclusion in a Boolean matrix product yields an
intermediate port, so a certified transition can be read as a colouring of the underlying chain.
See Section 6 of the paper.
-/

namespace SubcubicLocallyIrregular.Ports

instance (p q : Port) : Decidable (link p q) := by
  unfold link
  infer_instance

instance (s : Site) (o : Option Hue) (c d : Hue) : Decidable (third s o c d) := by
  cases s <;> cases o <;> unfold third <;> infer_instance

instance (s : Site) (p q : Port) : Decidable (site s p q) := by
  unfold site
  infer_instance

instance (z : Fin 3 → Option Port) (c : Fin 3 → Hue) : Decidable (triangleWith z c) := by
  unfold triangleWith
  infer_instance

instance (z : Fin 3 → Option Port) : Decidable (triangle z) := by
  unfold triangle
  infer_instance

instance (s : Tile) (p q : Port) : Decidable (tile s p q) := by
  cases s with
  | point s => exact inferInstanceAs (Decidable (site s p q))
  | triangular d => cases d <;> unfold tile <;> infer_instance

instance (z : Fin 3 → Port) : Decidable (star z) := by
  unfold star
  infer_instance

/-- Encode a hue and a count of other edges as one of nine indices. -/
def portIndex (p : Port) : ℕ := 3 * p.hue.val + p.extra.val

/-- Decode the hue and extra count from the two lowest base-three digits. -/
def portOfIndex (i : ℕ) : Port := ⟨Fin.ofNat 3 (i / 3), Fin.ofNat 3 i⟩

/-- The nine-bit row listing possible second ports for a given first index. -/
def matrixRow (m i : ℕ) : ℕ := (m >>> (9 * i)) &&& 511

/-- Membership in the relation represented by nine consecutive nine-bit rows. -/
def member (m : ℕ) (p q : Port) : Prop :=
  (matrixRow m (portIndex p)).testBit (portIndex q) = true

instance (m : ℕ) (p q : Port) : Decidable (member m p q) := by
  unfold member
  infer_instance

/-- The union of second-factor rows reachable through the first relation at the given index. -/
def productRow (a b i : ℕ) : ℕ :=
  (List.range 9).foldr
    (fun k s => if (matrixRow a i).testBit k then matrixRow b k ||| s else s) 0

/-- Test rowwise inclusion in a Boolean matrix product. -/
def productCheck (small left right : ℕ) : Bool :=
  (List.range 9).all fun i =>
    let r := matrixRow small i
    r &&& productRow left right i == r

/-- Every set bit of a relation contained in a checked Boolean product has an intermediate port
witnessing both factors. -/
theorem productCheck_sound {small left right : ℕ} {p q : Port}
    (h : productCheck small left right = true) (hm : member small p q) :
    ∃ z, member left p z ∧ member right z q := by
  have hi : portIndex p < 9 := by
    have hc := p.hue.isLt
    have he := p.extra.isLt
    unfold portIndex
    omega
  unfold productCheck at h
  have hrow := eq_of_beq (List.all_eq_true.mp h _ (List.mem_range.mpr hi))
  unfold member at hm
  have hbit : (productRow left right (portIndex p)).testBit (portIndex q) = true := by
    simpa only [Nat.testBit_and, hm, Bool.true_and] using
      congrArg (fun x : ℕ => x.testBit (portIndex q)) hrow
  let addRow (k s : ℕ) := if (matrixRow left (portIndex p)).testBit k then matrixRow right k ||| s else s
  have extract (ks : List ℕ) : (ks.foldr addRow 0).testBit (portIndex q) = true →
      ∃ k ∈ ks, (matrixRow left (portIndex p)).testBit k = true ∧
        (matrixRow right k).testBit (portIndex q) = true := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      intro hb
      by_cases hk : (matrixRow left (portIndex p)).testBit k = true
      · simp only [List.foldr_cons, addRow, ite_eq_left hk, Nat.testBit_or, Bool.or_eq_true_iff] at hb
        rcases hb with here | later
        · exact ⟨k, List.mem_cons_self, hk, here⟩
        · obtain ⟨j, hj, hj'⟩ := ih later
          exact ⟨j, List.mem_cons_of_mem _ hj, hj'⟩
      · simp only [List.foldr_cons, addRow, ite_eq_right hk] at hb
        obtain ⟨j, hj, hj'⟩ := ih hb
        exact ⟨j, List.mem_cons_of_mem _ hj, hj'⟩
  obtain ⟨k, hk, hleft, hright⟩ := extract (List.range 9) hbit
  have hk' := List.mem_range.mp hk
  have encode : portIndex (portOfIndex k) = k := by
    interval_cases k <;> decide
  exact ⟨portOfIndex k, by simpa only [member, encode] using hleft,
    by simpa only [member, encode] using hright⟩

/-- Index the five ordinary sites, starting with bare and red, then the three binary demands. -/
def siteCode : Site → Nat
  | .bare => 0
  | .red => 1
  | .branch d => 2 + d.val

/-- End relation for a linking edge followed by the specified ordinary site. -/
def pointIncoming (s : Site) : Nat := ArmCertificate.incoming[siteCode s]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- One ordinary site consumes a linking edge and leaves its outgoing port. -/
theorem pointIncoming_sound (s : Site) (p q : Port) :
    member (pointIncoming s) p q → ∃ a, link p a ∧ site s a q := by
  exact (by decide : ∀ (t : Site) (a b : Port),
    member (pointIncoming t) a b → ∃ x, link a x ∧ site t x b) s p q

end SubcubicLocallyIrregular.Ports
