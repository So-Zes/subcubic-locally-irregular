import SubcubicLocallyIrregular.FinStatement

/-!
# Removing a cubic vertex on three nonbridges

Each component left by deletion contains at least two neighbours of the vertex. With just three
neighbours there can be only one component. See Section 4 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- A cubic vertex whose three incident edges lie on cycles can be removed
without disconnecting the graph. -/
theorem connected_delete_of_cubic_nonbridges {V : Type*} [Finite V]
    {G : SimpleGraph V} {u : V} (hconn : G.Connected)
    (hthree : (G.neighborSet u).ncard = 3)
    (hnb : ∀ v, G.Adj u v → ¬G.IsBridge s(u, v)) :
    (G.induce ({u}ᶜ : Set V)).Connected := by
  classical
  let S : Set V := {u}ᶜ
  let D := G.induce S
  have enter {H : SimpleGraph V} (hle : H ≤ G) (v : S) (hr : H.Reachable u v) :
      ∃ a : S, H.Adj u a ∧ D.Reachable a v := by
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have hn : ¬p.Nil := fun h => v.property h.eq.symm
    have hnod := hp.support_nodup
    rw [← SimpleGraph.Walk.cons_support_tail hn] at hnod
    have hs : ∀ x ∈ p.tail.support, x ∈ S := by
      intro x hx hx0
      obtain rfl := Set.mem_singleton_iff.mp hx0
      exact (List.nodup_cons.mp hnod).1 hx
    have hle' : H.induce S ≤ D := by
      intro x y hxy
      exact hle hxy
    exact ⟨⟨p.snd, hs _ p.tail.start_mem_support⟩, p.adj_snd hn,
      (p.tail.induce S hs).reachable.mono hle'⟩
  have mate (a : S) (ha : G.Adj u a) :
      ∃ b : S, G.Adj u b ∧ (a : V) ≠ b ∧ D.Reachable a b := by
    obtain ⟨b, hb, hr⟩ := enter (G.deleteEdges_le {s(u, (a : V))}) a
      (ha.reachable.reachable_deleteEdges_of_not_isBridge (hnb _ ha))
    obtain ⟨hgb, havoid⟩ := SimpleGraph.deleteEdges_adj.mp hb
    refine ⟨b, hgb, ?_, hr.symm⟩
    intro h
    exact havoid (by simp [h])
  obtain ⟨v, hv⟩ : (G.neighborSet u).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have ha : G.Adj u v := hv
  let : Nonempty S := ⟨⟨v, ha.ne.symm⟩⟩
  change D.Connected
  constructor
  intro x y
  obtain ⟨a, ha, hax⟩ := enter le_rfl x (hconn u x)
  obtain ⟨b, hb, hab, habR⟩ := mate a ha
  obtain ⟨c, hc, hcy⟩ := enter le_rfl y (hconn u y)
  obtain ⟨d, hd, hcd, hcdR⟩ := mate c hc
  by_contra hn
  have separate {i j : S} (hi : D.Reachable x i) (hj : D.Reachable j y) : (i : V) ≠ j := by
    intro h
    have he : i = j := Subtype.ext h
    subst j
    exact hn (hi.trans hj)
  have hs : ({(a : V), (b : V), (c : V), (d : V)} : Set V) ⊆ G.neighborSet u :=
    Set.insert_subset ha (Set.insert_subset hb (Set.insert_subset hc
      (Set.singleton_subset_iff.mpr hd)))
  have hfour : ({(a : V), (b : V), (c : V), (d : V)} : Set V).ncard = 4 :=
    Set.ncard_eq_four.mpr ⟨a, b, c, d, hab, separate hax.symm hcy,
      separate hax.symm (hcdR.symm.trans hcy), separate (hax.symm.trans habR) hcy,
      separate (hax.symm.trans habR) (hcdR.symm.trans hcy), hcd, rfl⟩
  have hle := Set.ncard_le_ncard hs
  omega

end SubcubicLocallyIrregular
