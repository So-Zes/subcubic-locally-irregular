import SubcubicLocallyIrregular.Ports.PendantCycle
import SubcubicLocallyIrregular.Ports.RingRows
import SubcubicLocallyIrregular.Decomposition.CactusCases

/-!
# Centres around a single cycle

Choose one centre and move one of its spokes into the binary pendant cycle. At the remaining red
spokes the local counts differ, including the two retained at the chosen centre. See Section 7
of the paper.
-/

namespace SubcubicLocallyIrregular

open Ports

/-- A subcubic vertex with two given neighbours has at most one further neighbour. -/
theorem optional_third_neighbour {V : Type*} [Finite V] {G : SimpleGraph V} {x l r : V}
    (hd : (G.neighborSet x).ncard ≤ 3) (hl : G.Adj x l) (hr : G.Adj x r) (hlr : l ≠ r) :
    ∃ o : Option V, (∀ z, o = some z → z ≠ l ∧ z ≠ r) ∧
      ∀ z, G.Adj x z ↔ z = l ∨ z = r ∨ o = some z := by
  classical
  by_cases h : ∃ z, G.Adj x z ∧ z ≠ l ∧ z ≠ r
  · obtain ⟨z, hz, hzl, hzr⟩ := h
    have hs : ({l, r, z} : Set V) ⊆ G.neighborSet x := by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact hl
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact hr
      exact (Set.mem_singleton_iff.mp hv) ▸ hz
    have he := Set.eq_of_subset_of_ncard_le hs (by simpa [hlr, hzl.symm, hzr.symm] using hd)
    refine ⟨some z, ?_, fun v => ?_⟩
    · rintro _ ⟨⟩
      exact ⟨hzl, hzr⟩
    · change v ∈ G.neighborSet x ↔ _
      rw [← he]
      simp [eq_comm]
  · refine ⟨none, by simp, fun v => ?_⟩
    constructor
    · intro hv
      by_cases hvl : v = l
      · exact Or.inl hvl
      by_cases hvr : v = r
      · exact Or.inr (Or.inl hvr)
      exact (h ⟨v, hv, hvl, hvr⟩).elim
    · rintro (rfl | rfl | hnone)
      · exact hl
      · exact hr
      · contradiction

namespace Ports

/-- The two ports at a vertex with exactly two edges of the given hues. -/
private def pairPorts (c d : Hue) : Fin 2 → Port := ![pin c [d], pin d [c]]

/-- The three ports at a vertex with exactly three edges of the given hues. -/
private def triplePorts (c d e : Hue) : Fin 3 → Port :=
  ![pin c [d, e], pin d [c, e], pin e [c, d]]

private theorem hue_ncard {m : ℕ} (p : Fin m → Port) (i : Fin m) :
    {j | (p j).hue = (p i).hue}.ncard =
      (Finset.univ.filter fun j => (p j).hue = (p i).hue).card := by
  let s := Finset.univ.filter fun j => (p j).hue = (p i).hue
  have hs : (s : Set (Fin m)) = {j | (p j).hue = (p i).hue} := by ext; simp [s]
  rw [← hs, Set.ncard_coe_finset]

/-- Realize the two cyclic incidences and an optional third incidence in their actual star. -/
theorem ring_site_row {V : Type*} {G : SimpleGraph V} {x l r : V} (o : Option V)
    (hlr : l ≠ r) (ho : ∀ z, o = some z → z ≠ l ∧ z ≠ r)
    (hn : ∀ v, G.Adj x v ↔ v = l ∨ v = r ∨ o = some v)
    (a b : Hue) (ext : V → Hue) :
    ∃ row : StarRow G x,
      row.get l = pin a (b :: (o.map ext).toList) ∧
      row.get r = pin b (a :: (o.map ext).toList) ∧
      ∀ z, o = some z → row.get z = pin (ext z) [a, b] := by
  classical
  cases o with
  | none =>
    let ns : Fin 2 → V := ![l, r]
    have inj : Function.Injective ns := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [ns]
    let f : Fin 2 ↪ V := ⟨ns, inj⟩
    have enum (v : V) : G.Adj x v ↔ v ∈ Set.range f := by
      rw [hn]
      constructor
      · rintro (rfl | rfl | h)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · contradiction
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [f, ns]
    have counts : ∀ (c d : Hue) (i : Fin 2), ((pairPorts c d) i).extra.val + 1 =
        (Finset.univ.filter fun j => (pairPorts c d j).hue = (pairPorts c d i).hue).card := by
      decide
    obtain ⟨row, hr⟩ := star_row_of_ports f enum (pairPorts a b)
      (fun i => (counts a b i).trans (hue_ncard _ _).symm)
    exact ⟨row, hr 0, hr 1, by simp⟩
  | some z =>
    obtain ⟨hzl, hzr⟩ := ho z rfl
    let ns : Fin 3 → V := ![l, r, z]
    have inj : Function.Injective ns := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [ns]
    let f : Fin 3 ↪ V := ⟨ns, inj⟩
    have enum (v : V) : G.Adj x v ↔ v ∈ Set.range f := by
      rw [hn]
      constructor
      · rintro (rfl | rfl | hv)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, Option.some.inj hv⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [f, ns]
    have counts : ∀ (c d e : Hue) (i : Fin 3), ((triplePorts c d e) i).extra.val + 1 =
        (Finset.univ.filter fun j => (triplePorts c d e j).hue = (triplePorts c d e i).hue).card := by
      decide
    obtain ⟨row, hr⟩ := star_row_of_ports f enum (triplePorts a b (ext z))
      (fun i => (counts a b (ext z) i).trans (hue_ncard _ _).symm)
    exact ⟨row, hr 0, hr 1, fun _ h => by cases h; exact hr 2⟩

/-- Every incidence of a monochromatic cubic vertex has two companions. -/
def cubic_mono_row {V : Type*} {G : SimpleGraph V} {x : V}
    (hd : (G.neighborSet x).ncard = 3) (c : Hue) : StarRow G x where
  get _ := ⟨c, 2⟩
  count _ _ := by simpa [SimpleGraph.neighborSet] using hd.symm

open Classical in
/-- Giving one edge at a cubic vertex a binary hue leaves a pair of red edges. -/
noncomputable def cubic_row_with_one_blue {V : Type*} [Finite V] {G : SimpleGraph V}
    {x z : V} (hd : (G.neighborSet x).ncard = 3) (hz : G.Adj x z)
    (c : Hue) (hc : c ≠ 2) : StarRow G x where
  get v := if v = z then ⟨c, 0⟩ else ⟨2, 1⟩
  count v _ := by
    by_cases hv : v = z
    · subst v
      have hs : {y | G.Adj x y ∧
          (if y = z then (⟨c, 0⟩ : Port) else ⟨2, 1⟩).hue = c} = {z} := by
        ext y
        by_cases hy : y = z <;> simp [hy, hz, hc.symm]
      simp [hs]
    · have hs : {y | G.Adj x y ∧
          (if y = z then (⟨c, 0⟩ : Port) else ⟨2, 1⟩).hue = 2} =
          G.neighborSet x \ {z} := by
        ext y
        by_cases hy : y = z <;> simp [hy, hc, SimpleGraph.mem_neighborSet]
      simp [hv, hs, Set.ncard_sdiff_singleton_of_mem (show z ∈ G.neighborSet x from hz), hd]

end Ports

/-- A cyclic numbering may start at any chosen index. -/
def rotate_cycle {k : ℕ} (j : Fin (k + 3)) :
    SimpleGraph.cycleGraph (k + 3) ≃g SimpleGraph.cycleGraph (k + 3) where
  toEquiv := Equiv.addRight j
  map_rel_iff' := by
    intro x y
    change (SimpleGraph.cycleGraph (k + 3)).Adj (x + j) (y + j) ↔ _
    simp only [SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

/-- In cyclic order every adjacency goes to the preceding or following vertex. -/
theorem cycle_neighbours {k : ℕ} (i j : Fin (k + 3)) :
    (SimpleGraph.cycleGraph (k + 3)).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  change j ∈ (SimpleGraph.cycleGraph (k + 3)).neighborSet i ↔ _
  rw [SimpleGraph.cycleGraph_neighborSet]
  rfl

/-- The predecessor and successor of a vertex in a numbered cycle of length at least three are
distinct. -/
theorem cycle_neighbours_ne {k : ℕ} (i : Fin (k + 3)) : i - 1 ≠ i + 1 := by
  have hh := SimpleGraph.cycleGraph_degree_three_le (v := i)
  rw [SimpleGraph.cycleGraph_degree_two_le] at hh
  intro he
  simp [he] at hh

private theorem pendant_ring_ports (h : PendantLaw) (k : ℕ) :
    ∃ (a b : Fin (k + 3) → Port) (c : Hue),
      c ≠ 2 ∧ (pin c [(a 0).hue, (b 0).hue]).extra ≠ 0 ∧
      (∀ i, (a i).hue ≠ 2 ∧ (b i).hue ≠ 2) ∧
      (∀ i, let rest := if i = 0 then [c] else []
            a i = pin (a i).hue ((b i).hue :: rest) ∧
            b i = pin (b i).hue ((a i).hue :: rest)) ∧
      ∀ i, link (b i) (a (i + 1)) := by
  let R (i : Fin (k + 3)) (a b : Port) :=
    (if i = 0 then site (.branch 0) a b else site .bare a b) ∧ a.hue ≠ 2 ∧ b.hue ≠ 2
  obtain ⟨p, q, hfirst, hp, hq, htail⟩ := h (k + 2) (by omega)
  have h0 : R 0 p q := by simpa [R] using And.intro hfirst (And.intro hp hq)
  have ht : chain (List.ofFn fun i : Fin (k + 2) => R i.succ) q p := by
    simpa only [R, Fin.succ_ne_zero, ite_false, List.ofFn_const] using htail
  obtain ⟨a, b, _, _, hr, hlink⟩ := ring_rows R h0 ht
  have hroot : site (.branch 0) (a 0) (b 0) := by simpa [R] using (hr 0).1
  obtain ⟨o, ht, ha, hb⟩ := hroot
  cases o with
  | none => contradiction
  | some c =>
    refine ⟨a, b, c, ht.1, ht.2, fun i => (hr i).2, ?_, hlink⟩
    intro i
    by_cases hi : i = 0
    · subst i
      exact ⟨by simpa using ha, by simpa using hb⟩
    · have hs : site .bare (a i) (b i) := by simpa [R, hi] using (hr i).1
      obtain ⟨o, ho, hx, hy⟩ := hs
      cases o with
      | none => exact ⟨by simpa [hi] using hx, by simpa [hi] using hy⟩
      | some c => contradiction

private theorem close_numbered_cycle {n k : ℕ} {G : SimpleGraph (Fin n)} {I : Set (Fin n)}
    (hind : ∀ ⦃u v⦄, u ∈ I → v ∈ I → ¬G.Adj u v)
    (e : SimpleGraph.cycleGraph (k + 3) ≃g InsideGraph G I)
    (outside : ∀ z : I, StarRow G z.val) (inside : ∀ i, StarRow G (e i).val)
    (hlink : ∀ i, link ((inside i).get (e (i + 1)).val) ((inside (i + 1)).get (e i).val))
    (hfixed : ∀ i (z : I), G.Adj (e i).val z.val →
      link ((inside i).get z.val) ((outside z).get (e i).val)) : SeparableWith G 3 := by
  classical
  let get (v u : Fin n) := if hv : v ∈ I then (outside ⟨v, hv⟩).get u
    else (inside (e.symm ⟨v, hv⟩)).get u
  have hout (z : I) (u) : get z.val u = (outside z).get u := by simp [get, z.property]
  have hin (i) (u) : get (e i).val u = (inside i).get u := by
    have hnot : (e i).val ∉ I := (e i).property
    simp only [get, dite_eq_right hnot]
    change (inside (e.symm (e i))).get u = (inside i).get u
    rw [e.symm_apply_apply]
  have cover (v : Fin n) : (∃ i, (e i).val = v) ∨ v ∈ I := by
    by_cases hv : v ∈ I
    · exact Or.inr hv
    · exact Or.inl ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
  let row (v : Fin n) : StarRow G v := {
    get := get v
    count := fun y hy => by
      rcases cover v with ⟨i, rfl⟩ | hv
      · simpa only [hin] using (inside i).count y hy
      · let z : I := ⟨v, hv⟩
        change (get z.val y).extra.val + 1 = {w | G.Adj z.val w ∧
          (get z.val w).hue = (get z.val y).hue}.ncard
        simpa only [hout] using (outside z).count y hy }
  apply separableWith_of_star_rows row
  intro u v huv
  change link (get u v) (get v u)
  rcases cover u with ⟨i, rfl⟩ | hu <;> rcases cover v with ⟨j, rfl⟩ | hv
  · have hij := (cycle_neighbours i j).mp (e.map_adj_iff.mp huv)
    simp only [hin]
    rcases hij with rfl | rfl
    · have hh := hlink (i - 1)
      rw [sub_add_cancel] at hh
      exact ⟨hh.1.symm, hh.2.symm⟩
    · exact hlink i
  · let z : I := ⟨v, hv⟩
    change link (get (e i).val z.val) (get z.val (e i).val)
    simpa only [hin, hout] using hfixed i z huv
  · let z : I := ⟨u, hu⟩
    change link (get z.val (e j).val) (get (e j).val z.val)
    rw [hout, hin]
    have hh := hfixed j z huv.symm
    exact ⟨hh.1.symm, hh.2.symm⟩
  · exact (hind hu hv huv).elim

/-- Move one spoke to the cycle and give the resulting pendant cycle a
binary colouring. -/
theorem separableWith_of_cycle_complement {n : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ u, deg G u ≤ 3) {I : Set (Fin n)} (hI : I.Nonempty)
    (hc : CactusComplement G I) (h : OnlyCycle G I) (hpend : Ports.PendantLaw) :
    SeparableWith G 3 := by
  classical
  obtain ⟨w, hw⟩ := hI
  have hw3 := hc.cubic hw
  obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (G.neighborSet w).ncard by omega)
  have hzI : z ∉ I := fun hi => hc.independent hw hi hz
  obtain ⟨k, ⟨φ⟩⟩ := h
  let j := φ.symm (⟨z, hzI⟩ : (Iᶜ : Set (Fin n)))
  let e : SimpleGraph.cycleGraph (k + 3) ≃g InsideGraph G I := (rotate_cycle j).trans φ
  let f (i : Fin (k + 3)) := (e i).val
  have finj : Function.Injective f := Subtype.coe_injective.comp e.injective
  have hbase : f 0 = z := by
    change (φ (0 + j)).val = z
    rw [zero_add]
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨z, hzI⟩)
  have hw0 : G.Adj w (f 0) := hbase.symm ▸ hz
  have adj (i j : Fin (k + 3)) : G.Adj (f i) (f j) ↔ j = i - 1 ∨ j = i + 1 :=
    e.map_rel_iff.trans (cycle_neighbours i j)
  have degree (v : Fin n) : (G.neighborSet v).ncard ≤ 3 := by
    let s := Finset.univ.filter (G.Adj v)
    have he : (s : Set (Fin n)) = G.neighborSet v := by ext; simp [s]
    rw [← he, Set.ncard_coe_finset]
    exact hdeg v
  choose o hother hstar using fun i => optional_third_neighbour (degree (f i))
    ((adj i _).mpr (Or.inl rfl)) ((adj i _).mpr (Or.inr rfl)) (finj.ne (cycle_neighbours_ne i))
  have spoke (i) (v : I) (hv : G.Adj (f i) v.val) : o i = some v.val := by
    have away (j) : v.val ≠ f j := by
      intro he
      have hi : f j ∈ I := he ▸ v.property
      exact (e j).property hi
    exact ((hstar i _).mp hv).resolve_left (away _) |>.resolve_left (away _)
  have o0 : o 0 = some w := spoke 0 ⟨w, hw⟩ hw0.symm
  obtain ⟨a, b, c, hcbin, hcroot, hbin, hpin, hlink⟩ := pendant_ring_ports hpend k
  let ext (i : Fin (k + 3)) (_ : Fin n) : Hue := if i = 0 then c else 2
  choose rows hl hr hs using fun i => ring_site_row (o i) (finj.ne (cycle_neighbours_ne i))
    (hother i) (hstar i) (a i).hue (b i).hue (ext i)
  have neutral : ∀ d e : Hue, d ≠ 2 → pin d [e, 2] = pin d [e] := by decide
  have sides (i) : (rows i).get (f (i - 1)) = a i ∧ (rows i).get (f (i + 1)) = b i := by
    rw [hl i, hr i]
    obtain ⟨ha, hb⟩ := hpin i
    by_cases hi : i = 0
    · subst i
      simpa [o0, ext] using And.intro ha.symm hb.symm
    · cases he : o i with
      | none => simpa [ext, hi] using And.intro ha.symm hb.symm
      | some y =>
        simpa [ext, hi, neutral _ _ (hbin i).1, neutral _ _ (hbin i).2] using
          And.intro ha.symm hb.symm
  let outside (v : I) : StarRow G v.val := if hv : v.val = w then
    cubic_row_with_one_blue (hc.cubic v.property) (hv.symm ▸ hw0) c hcbin
    else cubic_mono_row (hc.cubic v.property) 2
  apply close_numbered_cycle hc.independent e outside rows
  · intro i
    change link ((rows i).get (f (i + 1))) ((rows (i + 1)).get (f i))
    have he := (sides (i + 1)).1
    rw [add_sub_cancel_right] at he
    rw [(sides i).2, he]
    exact hlink i
  · intro i v hv
    have he := spoke i v hv
    change link ((rows i).get v.val) ((outside v).get (f i))
    rw [hs i v.val he]
    by_cases hi : i = 0
    · subst i
      have hvw := Option.some.inj (he.symm.trans o0)
      have hport : (outside v).get (f 0) = ⟨c, 0⟩ := by
        simp [outside, hvw, cubic_row_with_one_blue]
      rw [hport, show ext 0 v.val = c by simp [ext]]
      exact ⟨rfl, hcroot⟩
    · have red : ∀ d e : Hue, d ≠ 2 → e ≠ 2 → pin 2 [d, e] = ⟨2, 0⟩ := by decide
      have hred := red _ _ (hbin i).1 (hbin i).2
      have hne := finj.ne hi
      by_cases hvw : v.val = w
      · simp [ext, hi, hred, outside, hvw, cubic_row_with_one_blue, hne, link]
      · simp [ext, hi, hred, outside, hvw, cubic_mono_row, link]

end SubcubicLocallyIrregular
