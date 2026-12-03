import SubcubicLocallyIrregular.Reduction.PaletteInduction

/-!
# Reduction to connected graphs

Reindex each component, count its same-colour neighbours there and combine the resulting
three-colourings. This extends the connected four-to-three implication to every finite graph.
See Section 3 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A four-to-three reduction on connected graphs suffices for the full statement. -/
theorem target_of_connected_reduction
    (reduce : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, deg G v ≤ 3) →
      SeparableWith G 4 → G.Connected → SeparableWith G 3) : TargetProp := by
  classical
  apply target_of_four_to_three
  intro n G hdeg ⟨c, hc⟩
  have component (C : G.ConnectedComponent) :
      ∃ d : Sym2 (Fin n) → Fin 3, ∀ u v, u ∈ C.supp → G.Adj u v →
        colorDeg G d (d s(u, v)) u ≠ colorDeg G d (d s(u, v)) v := by
    let _ : Fintype C := Fintype.ofFinite C
    let m := Fintype.card C
    let e : Fin m ≃ C := (Fintype.equivFin C).symm
    let f (a : Fin m) : Fin n := (e a).val
    let K := C.toSimpleGraph.comap e
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    have covers (w : Fin n) (hw : w ∈ C.supp) : ∃ b, f b = w :=
      ⟨e.symm ⟨w, hw⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩
    have count (P : Fin n → Prop) (hP : ∀ w, P w → w ∈ C.supp) :
        (Finset.univ.filter fun b => P (f b)).card = (Finset.univ.filter P).card := by
      apply Finset.card_bij (fun b _ => f b)
      · intro b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
      · intro a _ b _ h
        exact hf h
      · intro w hw
        obtain ⟨b, rfl⟩ := covers w (hP w (Finset.mem_filter.mp hw).2)
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩
    have hdegK (a : Fin m) : deg K a ≤ 3 := by
      apply le_trans _ (hdeg (f a))
      exact (count (G.Adj (f a)) (fun _ h => C.mem_supp_of_adj_mem_supp (e a).prop h)).le
    have color_count {k : ℕ} (t : Sym2 (Fin n) → Fin k) (i : Fin k) (a : Fin m) :
        colorDeg K (t ∘ Sym2.map f) i a = colorDeg G t i (f a) := by
      unfold colorDeg
      convert count (fun w => G.Adj (f a) w ∧ t s(f a, w) = i)
        (fun _ h => C.mem_supp_of_adj_mem_supp (e a).prop h.1) using 1 <;>
        apply congrArg Finset.card <;> ext w <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hfour : SeparableWith K 4 := by
      refine ⟨c ∘ Sym2.map f, fun a b h => ?_⟩
      rw [color_count, color_count]
      exact hc (f a) (f b) h
    have hconn : K.Connected :=
      (SimpleGraph.Iso.comap e C.toSimpleGraph).connected_iff.mpr C.connected_toSimpleGraph
    obtain ⟨z, hz⟩ := reduce m K hdegK hfour hconn
    let d := Function.extend (Sym2.map f) z (fun _ => (0 : Fin 3))
    have hcomp : d ∘ Sym2.map f = z := Function.extend_comp (Sym2.map.injective hf) _ _
    have hpair (a b : Fin m) : d s(f a, f b) = z s(a, b) := congrFun hcomp s(a, b)
    have hcounts (i : Fin 3) (a : Fin m) : colorDeg G d i (f a) = colorDeg K z i a := by
      rw [← color_count, hcomp]
    refine ⟨d, fun u v hu huv => ?_⟩
    obtain ⟨a, rfl⟩ := covers u hu
    obtain ⟨b, rfl⟩ := covers v (C.mem_supp_of_adj_mem_supp hu huv)
    rw [hpair, hcounts, hcounts]
    exact hz a b huv
  choose d hd using component
  let label (u v : Fin n) := if G.Adj u v then d (G.connectedComponentMk u) s(u, v) else 0
  have hsym (u v : Fin n) : label u v = label v u := by
    by_cases h : G.Adj u v
    · simp only [label, ite_eq_left h, ite_eq_left h.symm]
      rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h,
        Sym2.eq_swap (a := u) (b := v)]
    · simp [label, h, show ¬G.Adj v u from fun hv => h hv.symm]
  let g : Sym2 (Fin n) → Fin 3 := Sym2.lift ⟨label, hsym⟩
  have hedge (u v : Fin n) (h : G.Adj u v) :
      g s(u, v) = d (G.connectedComponentMk u) s(u, v) := by
    simp [g, Sym2.lift_mk, label, h]
  have hcounts (u : Fin n) (i : Fin 3) :
      colorDeg G g i u = colorDeg G (d (G.connectedComponentMk u)) i u := by
    unfold colorDeg
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hw => by rw [hedge u w hw]
  refine ⟨g, fun u v huv => ?_⟩
  rw [hcounts, hcounts, hedge u v huv,
    ← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
  exact hd _ u v rfl huv

end SubcubicLocallyIrregular
