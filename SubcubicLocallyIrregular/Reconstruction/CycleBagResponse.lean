import SubcubicLocallyIrregular.Reconstruction.PureCycleCentres
import SubcubicLocallyIrregular.Ports.CycleTables

/-!
# Realizing a response on a numbered cycle

Represent each optional third edge by a bare, red or binary site. Closing the cycle at a
distinguished bridge produces complete rows meeting the other bridge demands and fixed red
spokes. See Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular

open Ports

/-- A local spoke links to a cubic red centre, or a local binary port avoids the prescribed remote
count. -/
private def permits : Option (Fin 3) → Port → Prop
  | none, p => p.hue = 2 ∧ p.extra ≠ 2
  | some d, p => p.hue ≠ 2 ∧ p.extra ≠ d

open Classical in
/-- The exterior neighbour calls for a red spoke if it is a centre and otherwise supplies its
bag's binary count. -/
private noncomputable def demand {V : Type*} {G : SimpleGraph V} {I : Set V}
    (d : CactusBag G I → Fin 3) (v : V) : Option (Fin 3) :=
  if hv : v ∈ I then none else some (d (bagOf (InsideGraph G I) ⟨v, hv⟩))

/-- Read the type of a cycle site from its optional exterior neighbour and that neighbour's
demand. -/
private def ringSite {V : Type*} (d : V → Option (Fin 3)) : Option V → Site
  | none => .bare
  | some v => match d v with | none => .red | some e => .branch e

private theorem local_cycle_row {V : Type*} {G : SimpleGraph V} {x l r : V}
    (o : Option V) (d : V → Option (Fin 3)) (hlr : l ≠ r)
    (ho : ∀ z, o = some z → z ≠ l ∧ z ≠ r)
    (hn : ∀ v, G.Adj x v ↔ v = l ∨ v = r ∨ o = some v) {p q : Port}
    (hs : site (ringSite d o) p q) : ∃ row : StarRow G x,
      row.get l = p ∧ row.get r = q ∧ ∀ z, o = some z → permits (d z) (row.get z) := by
  obtain ⟨e, ht, hp, hq⟩ := hs
  cases o with
  | none =>
    cases e with
    | some c => contradiction
    | none =>
      obtain ⟨row, ha, hb, _⟩ := ring_site_row none hlr ho hn p.hue q.hue (fun _ => 0)
      exact ⟨row, ha.trans hp.symm, hb.trans hq.symm, by simp⟩
  | some v =>
    cases he : d v with
    | none =>
      simp only [ringSite, he] at ht
      cases e with
      | none => contradiction
      | some c =>
        obtain ⟨row, ha, hb, hc⟩ := ring_site_row (some v) hlr ho hn p.hue q.hue (fun _ => c)
        refine ⟨row, ha.trans hp.symm, hb.trans hq.symm, ?_⟩
        rintro z ⟨⟩
        rw [hc v rfl, he]
        exact ht
    | some t =>
      simp only [ringSite, he] at ht
      cases e with
      | none => contradiction
      | some c =>
        obtain ⟨row, ha, hb, hc⟩ := ring_site_row (some v) hlr ho hn p.hue q.hue (fun _ => c)
        refine ⟨row, ha.trans hp.symm, hb.trans hq.symm, ?_⟩
        rintro z ⟨⟩
        rw [hc v rfl, he]
        exact ht

private theorem numbered_sites (hcycle : CycleLaw) {k : ℕ} (s : Fin (k + 3) → Site)
    (d : Fin 3) (hzero : s 0 = .branch d) (hgood : 0 < k ∨ d ≠ 1 ∨ ∃ i, s i = .red) :
    ∃ a b : Fin (k + 3) → Port, (∀ i, site (s i) (a i) (b i)) ∧
      ∀ i, link (b i) (a (i + 1)) := by
  let tail := List.ofFn (fun i : Fin (k + 2) => s i.succ)
  have hlen : tail.length = k + 2 := List.length_ofFn
  have hg : 3 ≤ tail.length ∨ d ≠ 1 ∨ Site.red ∈ tail := by
    rcases hgood with hk | hd | ⟨i, hi⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl hd)
    · right; right
      cases i using Fin.cases with
      | zero => rw [hzero] at hi; cases hi
      | succ i => exact List.mem_ofFn.mpr ⟨i, hi⟩
  obtain ⟨u, v, hfirst, htail⟩ := hcycle d tail (by omega) hg
  have hadj : chain (List.ofFn fun i : Fin (k + 2) => site (s i.succ)) v u := by
    simpa only [tail, List.map_ofFn, Function.comp_def] using htail
  obtain ⟨a, b, _, _, hs, hlinks⟩ := ring_rows (fun i => site (s i))
    (hzero.symm ▸ hfirst) hadj
  exact ⟨a, b, hs, hlinks⟩

/-- A numbered cycle realizes the binary bridge demands if its length is at least four, its
distinguished bridge has remote multiplicity different from two, or it has a centre spoke. -/
theorem cycle_bag_state {n : ℕ} {G : SimpleGraph (Fin n)} {I : Set (Fin n)}
    (hc : CactusComplement G I) (hd : ∀ x, (G.neighborSet x).ncard ≤ 3)
    (facts : BridgeTreeFacts (InsideGraph G I)) {b t : CactusBag G I}
    (ht : (bridgeTree (InsideGraph G I)).Adj b t) {k : ℕ}
    (iso : (SimpleGraph.cycleGraph (k + 3)) ≃g (bridgeCore (InsideGraph G I)).induce b.supp)
    (d : CactusBag G I → Fin 3) (hg : 0 < k ∨ d t ≠ 1 ∨ BagSpoke b)
    (hcycle : Ports.CycleLaw) :
    ∃ s : BagState G I (fun v => Ports.cubic_mono_row (hc.cubic v.property) 2) b,
      ∀ w, (bridgeTree (InsideGraph G I)).Adj b w →
        (s.view facts w).hue ≠ 2 ∧ (s.view facts w).extra ≠ d w := by
  classical
  let J := InsideGraph G I
  let firstEdge := facts.ends ht
  let firstSite : b.supp := ⟨firstEdge.val.1, firstEdge.property.2.1⟩
  let e : SimpleGraph.cycleGraph (k + 3) ≃g (bridgeCore J).induce b.supp :=
    (rotate_cycle (iso.symm firstSite)).trans iso
  let f (i : Fin (k + 3)) := (e i).val.val
  have finj : Function.Injective f :=
    Subtype.coe_injective.comp (Subtype.coe_injective.comp e.injective)
  have hzero : (e 0).val = firstEdge.val.1 := by
    change (iso (0 + iso.symm firstSite)).val = firstEdge.val.1
    rw [zero_add, iso.apply_symm_apply]
  have adj (i j : Fin (k + 3)) : G.Adj (f i) (f j) ↔ j = i - 1 ∨ j = i + 1 := by
    constructor
    · intro hxy
      have hJ : J.Adj (e i).val (e j).val := hxy
      have hK := facts.internal hJ ((e i).property.trans (e j).property.symm)
      exact (cycle_neighbours _ _).mp (e.map_rel_iff.mp hK)
    · intro hj
      have hK : (bridgeCore J).Adj (e i).val (e j).val :=
        e.map_rel_iff.mpr ((cycle_neighbours _ _).mpr hj)
      exact (J.deleteEdges_le _) hK
  choose o hother hstar using fun i => optional_third_neighbour (hd (f i))
    ((adj i _).mpr (Or.inl rfl)) ((adj i _).mpr (Or.inr rfl)) (finj.ne (cycle_neighbours_ne i))
  have centre (i) (z : I) (hz : G.Adj (f i) z.val) : o i = some z.val := by
    have away (j) : z.val ≠ f j := by
      intro he
      have hin : f j ∈ I := he ▸ z.property
      exact (e j).val.property hin
    exact ((hstar i _).mp hz).resolve_left (away _) |>.resolve_left (away _)
  have across (i) (y : (Iᶜ : Set (Fin n))) (hby : bagOf J y ≠ b)
      (hy : G.Adj (f i) y.val) : o i = some y.val := by
    have away (j) : y.val ≠ f j := by
      intro he
      have hyj : y = (e j).val := Subtype.ext he
      exact hby ((congrArg (bagOf J) hyj).trans (e j).property)
    exact ((hstar i _).mp hy).resolve_left (away _) |>.resolve_left (away _)
  let need := demand (G := G) (I := I) d
  have nc (z : I) : need z.val = none := by simp [need, demand, z.property]
  have nj (y : (Iᶜ : Set (Fin n))) : need y.val = some (d (bagOf J y)) := by
    have hout : y.val ∉ I := y.property
    simp [need, demand, hout, J]
  let s (i : Fin (k + 3)) := ringSite need (o i)
  have hsite_zero : s 0 = .branch (d t) := by
    have hy : G.Adj (f 0) firstEdge.val.2.val := by
      change G.Adj (e 0).val.val firstEdge.val.2.val
      rw [hzero]
      exact firstEdge.property.1
    have hbag : bagOf J firstEdge.val.2 = t := firstEdge.property.2.2
    have hn := across 0 firstEdge.val.2 (fun hb => ht.ne (hb.symm.trans hbag)) hy
    simp [s, hn, ringSite, nj, hbag]
  have hgood : 0 < k ∨ d t ≠ 1 ∨ ∃ i, s i = .red := by
    rcases hg with hk | ht | ⟨x, z, hxz⟩
    · exact Or.inl hk
    · exact Or.inr (Or.inl ht)
    · let i := e.symm x
      have hy : G.Adj (f i) z.val := by
        change G.Adj (e (e.symm x)).val.val z.val
        rwa [e.apply_symm_apply]
      exact Or.inr (Or.inr ⟨i, by simp [s, centre i z hy, ringSite, nc z]⟩)
  obtain ⟨a, q, hsites, hlink⟩ := numbered_sites hcycle s (d t) hsite_zero hgood
  choose rows hl hr hrest using fun i => local_cycle_row (o i) need (finj.ne (cycle_neighbours_ne i))
    (hother i) (hstar i) (hsites i)
  have forward (i) : link ((rows i).get (f (i + 1))) ((rows (i + 1)).get (f i)) := by
    have hback := hl (i + 1)
    rw [add_sub_cancel_right] at hback
    rw [hr, hback]
    exact hlink i
  let get (x : b.supp) := (rows (e.symm x)).get
  have hget (i) (y) : get (e i) y = (rows i).get y := by
    change (rows (e.symm (e i))).get y = _
    rw [e.symm_apply_apply]
  let row (x : b.supp) : StarRow G x.val.val := {
    get := get x
    count := fun y hy => by
      obtain ⟨i, rfl⟩ := e.surjective x
      simpa only [hget] using (rows i).count y hy }
  let state : BagState G I (fun v => cubic_mono_row (hc.cubic v.property) 2) b := {
    row := row
    inner := fun x y hxy => by
      obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, rfl⟩ := e.surjective y
      change link (get (e i) (f j)) (get (e j) (f i))
      rw [hget, hget]
      rcases (adj i j).mp hxy with rfl | rfl
      · have hab := forward (i - 1)
        rw [sub_add_cancel] at hab
        exact ⟨hab.1.symm, hab.2.symm⟩
      · exact forward i
    fixed := fun x z hxz => by
      obtain ⟨i, rfl⟩ := e.surjective x
      change link (get (e i) z.val) ⟨2, 2⟩
      rw [hget]
      have hh := hrest i z.val (centre i z hxz)
      rw [nc] at hh
      exact hh }
  refine ⟨state, fun w hw => ?_⟩
  let edge := facts.ends hw
  let x : b.supp := ⟨edge.val.1, edge.property.2.1⟩
  let i := e.symm x
  have hix : e i = x := e.apply_symm_apply _
  have hy : G.Adj (f i) edge.val.2.val := by
    change G.Adj (e i).val.val edge.val.2.val
    rw [hix]
    exact edge.property.1
  have hbag : bagOf J edge.val.2 = w := edge.property.2.2
  have hslot := across i edge.val.2 (fun hb => hw.ne (hb.symm.trans hbag)) hy
  have hh := hrest i edge.val.2.val hslot
  rw [nj, hbag] at hh
  have hview : state.view facts w = (rows i).get edge.val.2.val := by
    simp only [BagState.view, dite_eq_left hw]
    change get x edge.val.2.val = _
    rw [← hix, hget]
  rw [hview]
  exact hh

end SubcubicLocallyIrregular
