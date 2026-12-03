import SubcubicLocallyIrregular.Certificates.PortArithmetic
import SubcubicLocallyIrregular.Certificates.ArmPacked

/-!
# Simultaneous states on three arms

The direct-edge relation and 123 representatives cover arms of every length. Intersecting their
three sets of compatible endpoint states supplies the common star or triangle required at a
junction. See Section 6 of the paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- Three paths, at most one direct, joining a star to a star or triangle
have compatible local states simultaneously at both ends. -/
def ThetaLaw : Prop :=
  ∀ (ss : Fin 3 → List Tile), (∀ i j, ss i = [] → ss j = [] → i = j) →
    ∀ triangular : Bool, ∃ a b : Fin 3 → Port, star a ∧
      (if triangular then triangle (fun i => some (b i)) else star b) ∧
      ∀ i, arm (ss i) (a i) (b i)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Number the four possibilities for the third incidence of a triangular tile. -/
private def triangleIndex : Option (Fin 3) → ℕ
  | none => 0
  | some d => d.val + 1

/-- Number the five point tiles followed by the four triangular tiles. -/
private def tileIndex : Tile → ℕ
  | .point s => siteCode s
  | .triangular d => 5 + triangleIndex d

/-- An incoming edge followed by the internal relation of one tile. -/
private def incomingMatrix : Tile → ℕ
  | .point s => pointIncoming s
  | .triangular d => ArmPacked.triangleIncoming[triangleIndex d]!

/-- Two low bits give the exterior hue option. The higher ternary digits give the cycle hues. -/
private def localCode (d : Option (Fin 3)) (p q : Port) : ℕ :=
  ArmPacked.tileStates[81 * (5 + triangleIndex d) + 9 * portIndex p + portIndex q]! - 1

/-- Read three cyclically indexed edge hues from the base-three digits of a number. -/
private def ternaryHues (code : ℕ) (i : Fin 3) : Hue := Fin.ofNat 3 (code / 3 ^ i.val)

/-- The three internal edge hues in the witness for a triangular tile. -/
private def localEdges (d : Option (Fin 3)) (p q : Port) :=
  ternaryHues (localCode d p q / 4)

/-- The port at the first vertex of the triangular tile, opposite its incoming edge. -/
private def localFirst (d : Option (Fin 3)) (p q : Port) : Port :=
  pin p.hue [localEdges d p q 2, localEdges d p q 0]

/-- The port of the binary child incidence at the third vertex of a triangular tile. -/
private def localChild (d : Fin 3) (p q : Port) : Port :=
  pin (Fin.ofNat 3 (localCode (some d) p q % 4 - 1))
    [localEdges (some d) p q 1, localEdges (some d) p q 2]

private theorem bareTriangleWitness : ∀ p q : Port,
    member (incomingMatrix (.triangular none)) p q →
    link p (localFirst none p q) ∧
    triangleWith ![some (localFirst none p q), some q, none] (localEdges none p q) := by
  decide +kernel

private theorem branchTriangleWitness : ∀ (d : Fin 3) (p q : Port),
    member (incomingMatrix (.triangular (some d))) p q →
    link p (localFirst (some d) p q) ∧
    (localChild d p q).hue ≠ 2 ∧ (localChild d p q).extra ≠ d ∧
    triangleWith ![some (localFirst (some d) p q), some q, some (localChild d p q)]
      (localEdges (some d) p q) := by
  decide +kernel

private theorem incoming_sound (t : Tile) (p q : Port) :
    member (incomingMatrix t) p q → ∃ a, link p a ∧ tile t a q := by
  intro h
  cases t with
  | point s => exact pointIncoming_sound s p q h
  | triangular d =>
    cases d with
    | none =>
      obtain ⟨hl, ht⟩ := bareTriangleWitness p q h
      exact ⟨_, hl, _, ht⟩
    | some d =>
      obtain ⟨hl, hc, hd, ht⟩ := branchTriangleWitness d p q h
      exact ⟨_, hl, _, hc, hd, _, ht⟩

/-- End relation of a direct edge with no intervening tile. -/
private def directMatrix : ℕ := ArmPacked.direct[0]!

/-- The end relation with the given nonempty-arm index. -/
private def shortMatrix (i : Fin 123) : ℕ := ArmPacked.short[i.val]!

/-- Index of a relation realizable inside this one-tile arm. -/
private def seed (t : Tile) : Fin 123 :=
  Fin.ofNat 123 ArmPacked.tileSeed[tileIndex t]!

/-- Index of a relation realizable after prepending a tile to this arm representative. -/
private def prepend (t : Tile) (i : Fin 123) : Fin 123 :=
  Fin.ofNat 123 ArmPacked.tilePrepend[123 * tileIndex t + i.val]!

private theorem direct_sound : ∀ p q : Port, member directMatrix p q → link p q := by
  decide +kernel

private theorem seed_valid : ∀ t : Tile,
    productCheck (shortMatrix (seed t)) (incomingMatrix t) directMatrix = true := by
  decide +kernel

/-- Inspect finite arm indices eight at a time so each numerical proof stays small. -/
private theorem check_by_eight {n : ℕ} [NeZero n] {P : Fin n → Prop}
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

private theorem prepend_valid : ∀ (t : Tile) (i : Fin 123),
    productCheck (shortMatrix (prepend t i)) (incomingMatrix t) (shortMatrix i) = true := by
  intro t
  fin_cases t <;> apply check_by_eight <;> intro b <;> fin_cases b <;> decide +kernel

/-- A nonempty arm contains one of the 123 certified relations on its endpoint ports. -/
private theorem cover_nonempty (t : Tile) (ts : List Tile) :
    ∃ i, ∀ p q : Port, member (shortMatrix i) p q → arm (t :: ts) p q := by
  induction ts generalizing t with
  | nil =>
    refine ⟨seed t, ?_⟩
    intro p q h
    obtain ⟨b, hb, hq⟩ := productCheck_sound (seed_valid t) h
    obtain ⟨a, ha, hab⟩ := incoming_sound t p b hb
    exact ⟨a, b, ha, hab, direct_sound b q hq⟩
  | cons u us ih =>
    obtain ⟨i, hi⟩ := ih u
    refine ⟨prepend t i, ?_⟩
    intro p q h
    obtain ⟨b, hb, hq⟩ := productCheck_sound (prepend_valid t i) h
    obtain ⟨a, ha, hab⟩ := incoming_sound t p b hb
    exact ⟨a, b, ha, hab, hi b q hq⟩

/-- Choose the direct-edge relation at index zero or one of the nonempty-arm relations thereafter.
-/
private def armMatrix (i : Fin 124) : ℕ :=
  if i.val = 0 then directMatrix else ArmPacked.short[i.val - 1]!

private theorem cover_arm (ss : List Tile) : ∃ i : Fin 124,
    (i.val = 0 ↔ ss = []) ∧ ∀ p q, member (armMatrix i) p q → arm ss p q := by
  cases ss with
  | nil => exact ⟨0, by decide, direct_sound⟩
  | cons t ts =>
    obtain ⟨i, hi⟩ := cover_nonempty t ts
    refine ⟨i.succ, by simp, ?_⟩
    simpa [armMatrix, shortMatrix] using hi

/-- For each of the three arm positions, the table of compatible junction states. -/
private def support (tri : Bool) : Fin 3 → ArmPacked.Table :=
  if tri then ![ArmPacked.triSupport0, ArmPacked.triSupport1,
    ArmPacked.triSupport2]
  else ![ArmPacked.plainSupport0, ArmPacked.plainSupport1,
    ArmPacked.plainSupport2]

/-- The direct-arm support and the minimal supports used at each junction position. -/
private def floorTable (tri : Bool) : Fin 3 → ArmPacked.Table :=
  if tri then ![ArmPacked.triFloor0, ArmPacked.triFloor1, ArmPacked.triFloor2]
  else ![ArmPacked.plainFloor0, ArmPacked.plainFloor1, ArmPacked.plainFloor2]

/-- Indices of contained minimal supports for the nonempty-arm relations at each position. -/
private def floorChoices (tri : Bool) : Fin 3 → ArmPacked.Table :=
  if tri then ![ArmPacked.triFloorIndex0, ArmPacked.triFloorIndex1,
    ArmPacked.triFloorIndex2]
  else ![ArmPacked.plainFloorIndex0, ArmPacked.plainFloorIndex1,
    ArmPacked.plainFloorIndex2]

/-- The number of inclusion-minimal supports for nonempty arms. Slot zero is the direct arm. -/
private def floorCount (tri : Bool) : Fin 3 → ℕ :=
  if tri then ![19,24,20] else ![31,50,43]

/-- Choose the direct-arm support or a contained minimal support for this relation and position.
-/
private def floorIndex (tri : Bool) (pos : Fin 3) (i : Fin 124) : Fin (floorCount tri pos + 1) :=
  if i.val = 0 then 0 else Fin.ofNat _ ((floorChoices tri pos)[i.val - 1]! + 1)

/-- Every set bit in the first support mask also occurs in the second. -/
private def maskSubset (x y : ℕ) : Prop := x &&& y = x

private instance (x y : ℕ) : Decidable (maskSubset x y) := inferInstanceAs (Decidable (x &&& y = x))

private theorem maskSubset_apply {x y j : ℕ} (h : maskSubset x y) (hj : x.testBit j = true) :
    y.testBit j = true := by
  have e := congrArg (fun v : ℕ => v.testBit j) h
  simpa [hj] using e

private theorem floors_valid : ∀ (tri : Bool) (pos : Fin 3) (i : Fin 124),
    let j := floorIndex tri pos i
    (j.val = 0 ↔ i.val = 0) ∧ maskSubset (floorTable tri pos)[j.val]! (support tri pos)[i.val]! := by
  intro tri pos
  cases tri <;> fin_cases pos <;> decide +kernel

/-- Candidate lower bounds on supports common to the first two arms, distinguished by use of a
direct edge. -/
private def pairFloor (tri used : Bool) : ArmPacked.Table :=
  if tri then (if used then ArmPacked.triPairFloor1 else ArmPacked.triPairFloor0)
  else if used then ArmPacked.plainPairFloor1 else ArmPacked.plainPairFloor0

/-- Indices selecting a common lower bound for the first two arms. -/
private def pairChoices (tri used : Bool) : ArmPacked.Table :=
  if tri then (if used then ArmPacked.triPairIndex1 else ArmPacked.triPairIndex0)
  else if used then ArmPacked.plainPairIndex1 else ArmPacked.plainPairIndex0

/-- The largest permitted index of a pair lower bound for the given endpoint and direct-edge flag.
-/
private def pairCount (tri used : Bool) : ℕ :=
  if tri then (if used then 8 else 25) else if used then 11 else 26

/-- At least one of the two arm indices denotes a direct edge. -/
private def usesDirect (x y : ℕ) : Bool := x == 0 || y == 0

/-- Pairs with a direct arm are ordered by whether the first or second arm is direct.
All other pairs are indexed in row-major order. -/
private def pairIndex (tri : Bool) (x y : ℕ) : Fin (pairCount tri (usesDirect x y) + 1) :=
  let used := usesDirect x y
  let slot := if x = 0 then y - 1 else if y = 0 then floorCount tri 1 + x - 1
    else (x - 1) * floorCount tri 1 + (y - 1)
  Fin.ofNat _ (pairChoices tri used)[slot]!

private theorem pairs_valid : ∀ (tri : Bool) (x : Fin (floorCount tri 0 + 1))
    (y : Fin (floorCount tri 1 + 1)), (x.val ≠ 0 ∨ y.val ≠ 0) →
    maskSubset (pairFloor tri (usesDirect x.val y.val))[(pairIndex tri x.val y.val).val]!
      ((floorTable tri 0)[x.val]! &&& (floorTable tri 1)[y.val]!) := by
  intro tri
  cases tri <;> apply check_by_eight <;> intro b <;> fin_cases b <;> decide +kernel

private theorem meets_third : ∀ (tri used : Bool) (k : Fin (pairCount tri used + 1))
    (z : Fin (floorCount tri 2 + 1)), (used = true → z.val ≠ 0) →
    (pairFloor tri used)[k.val]! &&& (floorTable tri 2)[z.val]! ≠ 0 := by
  intro tri used
  cases tri <;> cases used <;> apply check_by_eight <;> intro b <;> fin_cases b <;> decide +kernel

private theorem support_bound : ∀ (tri : Bool) (i : Fin 124),
    (support tri 0)[i.val]! < 2 ^ 38 := by
  decide +kernel

/-- A bit common to the three support masks selects a simultaneous endpoint witness. -/
private theorem select_hub (tri : Bool) (f : Fin 3 → Fin 124)
    (direct_unique : ∀ i j, (f i).val = 0 → (f j).val = 0 → i = j) :
    ∃ k : Fin 38, ∀ i : Fin 3, (support tri i)[(f i).val]!.testBit k.val = true := by
  let x := floorIndex tri 0 (f 0)
  let y := floorIndex tri 1 (f 1)
  let z := floorIndex tri 2 (f 2)
  let used := usesDirect x.val y.val
  let c := pairIndex tri x.val y.val
  have hx := floors_valid tri 0 (f 0)
  have hy := floors_valid tri 1 (f 1)
  have hz := floors_valid tri 2 (f 2)
  have hxy : x.val ≠ 0 ∨ y.val ≠ 0 := by
    by_cases e : x.val = 0
    · right
      intro g
      exact (by decide : (0 : Fin 3) ≠ 1) (direct_unique 0 1 (hx.1.mp e) (hy.1.mp g))
    · exact Or.inl e
  have hthird : used = true → z.val ≠ 0 := by
    intro h e
    change (x.val == 0 || y.val == 0) = true at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (by decide : (0 : Fin 3) ≠ 2)
        (direct_unique 0 2 (hx.1.mp (eq_of_beq h)) (hz.1.mp e))
    · exact (by decide : (1 : Fin 3) ≠ 2)
        (direct_unique 1 2 (hy.1.mp (eq_of_beq h)) (hz.1.mp e))
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (meets_third tri used c z hthird)
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  have h12 := maskSubset_apply (pairs_valid tri x y hxy) hj.1
  rw [Nat.testBit_and, Bool.and_eq_true] at h12
  have h0 := maskSubset_apply hx.2 h12.1
  have h1 := maskSubset_apply hy.2 h12.2
  have h2 := maskSubset_apply hz.2 hj.2
  have hjlt : j < 38 := by
    by_contra! hlarge
    exact (Nat.not_le_of_gt (support_bound tri (f 0)))
      ((Nat.pow_le_pow_right (by decide : 0 < 2) hlarge).trans (Nat.ge_two_pow_of_testBit h0))
  refine ⟨⟨j, hjlt⟩, ?_⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Six base-nine port indices, with the three ports of the initial star first. -/
private def hubCode (tri : Bool) (k : Fin 38) : ℕ :=
  if tri then ArmPacked.triHubs[k.val % 22]! else ArmPacked.plainHubs[k.val]!

/-- Decode one of the three ports at the initial or terminal end of a junction witness. -/
private def hubPort (tri : Bool) (k : Fin 38) (offset : ℕ) (i : Fin 3) : Port :=
  portOfIndex ((hubCode tri k / 9 ^ (offset + i.val)) % 9)

/-- The three internal edge colours of the triangle in a junction witness. -/
private def hubEdges (k : Fin 38) := ternaryHues ArmPacked.triHubEdges[k.val % 22]!

private theorem triangular_hubs : ∀ k : Fin 38, star (hubPort true k 0) ∧
    triangleWith (fun i => some (hubPort true k 3 i)) (hubEdges k) := by
  decide +kernel

private theorem hub_valid (tri : Bool) (k : Fin 38) : star (hubPort tri k 0) ∧
    (if tri then triangle (fun i => some (hubPort tri k 3 i)) else star (hubPort tri k 3)) := by
  cases tri with
  | false =>
    exact (by decide +kernel : ∀ h : Fin 38, star (hubPort false h 0) ∧ star (hubPort false h 3)) k
  | true =>
    obtain ⟨a, b⟩ := triangular_hubs k
    exact ⟨a, _, b⟩

private theorem support_sound : ∀ (tri : Bool) (pos : Fin 3) (i : Fin 124) (k : Fin 38),
    (support tri pos)[i.val]!.testBit k.val = true →
    member (armMatrix i) (hubPort tri k 0 pos) (hubPort tri k 3 pos) := by
  intro tri pos
  cases tri <;> fin_cases pos <;> apply check_by_eight <;> intro b <;>
    fin_cases b <;> decide +kernel

/-- Three arms, at most one direct, can be joined simultaneously at a star and a second star or
triangle. -/
theorem theta_tables : ThetaLaw := by
  intro ss hunique tri
  choose ix heq hcover using fun i => cover_arm (ss i)
  obtain ⟨k, hk⟩ := select_hub tri ix
    (fun i j hi hj => hunique i j ((heq i).mp hi) ((heq j).mp hj))
  obtain ⟨ha, hb⟩ := hub_valid tri k
  exact ⟨_, _, ha, hb, fun i => hcover i _ _ (support_sound tri i (ix i) k (hk i))⟩

end SubcubicLocallyIrregular.Ports
