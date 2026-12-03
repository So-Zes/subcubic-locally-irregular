import SubcubicLocallyIrregular.FinStatement

/-!
# A sparse subgraph across a bipartition

Hall representatives let us retain two edges at each cubic vertex of the second shore while
using at most two edges at each vertex of the first. This subgraph determines the colours of the
cubic stars. See Section 3 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A subcubic bipartite graph has a degree-two subgraph retaining two edges
at every originally cubic vertex on the false shore. -/
theorem exists_thin_shore {n : ℕ} {G : SimpleGraph (Fin n)} (side : Fin n → Bool)
    (hdeg : ∀ v, deg G v ≤ 3) (hcross : ∀ u v, G.Adj u v → side u ≠ side v) :
    ∃ K ≤ G, (∀ v, deg K v ≤ 2) ∧
      ∀ v, side v = false → deg G v = 3 → deg K v = 2 := by
  classical
  let N (H : SimpleGraph (Fin n)) (v : Fin n) := Finset.univ.filter (H.Adj v)
  have mem (H : SimpleGraph (Fin n)) (v w : Fin n) : w ∈ N H v ↔ H.Adj v w := by
    simp [N]
  let A := {v : Fin n // side v = true ∧ deg G v = 3}
  let choices (a : A) := N G a.val
  have hall (s : Finset A) : s.card ≤ (s.biUnion choices).card := by
    apply Nat.le_of_mul_le_mul_right ?_ (by decide : 0 < 3)
    apply Finset.card_mul_le_card_mul (fun (a : A) (w : Fin n) => G.Adj a.val w)
    · intro a ha
      apply le_trans a.prop.2.ge
      apply Finset.card_le_card
      intro w hw
      exact (Finset.mem_bipartiteAbove _).mpr
        ⟨Finset.mem_biUnion.mpr ⟨a, ha, hw⟩, (mem G a.val w).mp hw⟩
    · intro w _
      apply le_trans _ (hdeg w)
      apply Finset.card_le_card_of_injOn (fun a : A => a.val)
      · intro a ha
        exact (mem G w a.val).mpr ((Finset.mem_bipartiteBelow _).mp ha).2.symm
      · exact Subtype.val_injective.injOn
  obtain ⟨mate, hinj, hmate⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  -- Each matched vertex drops the edge to its mate. Other nonisolated vertices
  -- choose any incident edge; only choices on the false shore are used.
  let base (v : Fin n) := if h : (N G v).Nonempty then h.choose else v
  let pick := Function.extend mate (fun a : A => a.val) base
  have pick_mate (a : A) : pick (mate a) = a.val := hinj.extend_apply _ _ a
  have pick_mem (v : Fin n) (hv : (N G v).Nonempty) : pick v ∈ N G v := by
    by_cases h : ∃ a, mate a = v
    · obtain ⟨a, rfl⟩ := h
      rw [pick_mate]
      exact (mem G _ _).mpr ((mem G _ _).mp (hmate a)).symm
    · rw [show pick v = base v from Function.extend_apply' _ _ v h]
      simpa only [base, dite_eq_left hv] using hv.choose_spec
  let K : SimpleGraph (Fin n) := {
    Adj u v := G.Adj u v ∧ (side u = false → v ≠ pick u) ∧ (side v = false → u ≠ pick v)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hKG : K ≤ G := fun _ _ h => h.1
  have false_neighbors (v : Fin n) (hs : side v = false) :
      N K v = (N G v).erase (pick v) := by
    ext w
    rw [mem, Finset.mem_erase, mem]
    constructor
    · intro h
      exact ⟨h.2.1 hs, h.1⟩
    · rintro ⟨hne, h⟩
      exact ⟨h, fun _ => hne, fun hw => ((hcross v w h) (hs.trans hw.symm)).elim⟩
  have false_degree (v : Fin n) (hs : side v = false) (hc : deg G v = 3) :
      deg K v = 2 := by
    have hcard : (N G v).card = 3 := hc
    have hv : (N G v).Nonempty := Finset.card_pos.mp (by omega)
    change (N K v).card = 2
    rw [false_neighbors v hs, Finset.card_erase_of_mem (pick_mem v hv), hcard]
  refine ⟨K, hKG, ?_, false_degree⟩
  intro v
  by_cases hc : deg G v = 3
  · cases hs : side v with
    | false => exact (false_degree v hs hc).le
    | true =>
      let a : A := ⟨v, hs, hc⟩
      have hv : mate a ∈ N G v := hmate a
      have hs' : side (mate a) = false := Bool.eq_false_of_not_eq_true fun h =>
        (hcross v (mate a) ((mem G _ _).mp hv)) (hs.trans h.symm)
      have hsub : N K v ⊆ (N G v).erase (mate a) := by
        intro w hw
        have hk := (mem K v w).mp hw
        refine Finset.mem_erase.mpr ⟨?_, (mem G v w).mpr (hKG hk)⟩
        rintro rfl
        exact hk.2.2 hs' (pick_mate a).symm
      calc
        deg K v ≤ ((N G v).erase (mate a)).card := Finset.card_le_card hsub
        _ = 2 := by rw [Finset.card_erase_of_mem hv, show (N G v).card = 3 from hc]
  · have hmono : deg K v ≤ deg G v := Finset.card_le_card
        (show N K v ⊆ N G v from fun w hw => (mem G v w).mpr (hKG ((mem K v w).mp hw)))
    have hb := hdeg v
    omega

end SubcubicLocallyIrregular
