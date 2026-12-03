import SubcubicLocallyIrregular.Decomposition.CactusComplement
import SubcubicLocallyIrregular.Decomposition.NumberCycleBag
import SubcubicLocallyIrregular.Reconstruction.BagStates

/-!
# Choosing the type of root

A connected complement is a single cycle, has an eligible cycle incident with a bridge, or has
only point bags and triangles without centre spokes. These cases determine the reconstruction.
See Section 7 of the paper.
-/

namespace SubcubicLocallyIrregular

/-- The graph inside the bag is a cycle with three plus the given number of vertices. -/
def NumberedBag {V : Type*} {G : SimpleGraph V} {I : Set V} (b : CactusBag G I)
    (k : ℕ) : Prop := Nonempty
  ((SimpleGraph.cycleGraph (k + 3)) ≃g (bridgeCore (InsideGraph G I)).induce b.supp)

/-- Some vertex in the bag has a neighbour among the removed cubic centres. -/
def BagSpoke {V : Type*} {G : SimpleGraph V} {I : Set V} (b : CactusBag G I) : Prop :=
  ∃ (x : b.supp) (v : I), G.Adj x.val.val v.val

/-- A cycle bag incident with a bridge and having length at least four or a spoke to a centre. -/
def GoodRoot {V : Type*} {G : SimpleGraph V} {I : Set V} (b : CactusBag G I) : Prop :=
  (∃ c, (bridgeTree (InsideGraph G I)).Adj b c) ∧
    ∃ k, NumberedBag b k ∧ (0 < k ∨ BagSpoke b)

/-- The whole connected complement can be cyclically numbered as a single simple cycle. -/
def OnlyCycle {V : Type*} (G : SimpleGraph V) (I : Set V) : Prop :=
  ∃ k : ℕ, Nonempty ((SimpleGraph.cycleGraph (k + 3)) ≃g InsideGraph G I)

/-- Each bag consists of a single vertex or a triangle with no edge to a centre. -/
def TriangleBags {V : Type*} (G : SimpleGraph V) (I : Set V) : Prop :=
  ∀ b : CactusBag G I, b.supp.Subsingleton ∨ NumberedBag b 0 ∧ ¬BagSpoke b

/-- A pure cycle, a cycle at which the construction can be rooted, or a
tree of points and red-free triangles exhaust the possibilities. -/
theorem cactus_cases {V : Type*} [Finite V] {G : SimpleGraph V} {I : Set V}
    (h : CactusComplement G I) :
    OnlyCycle G I ∨ (∃ b : CactusBag G I, GoodRoot b) ∨ TriangleBags G I := by
  classical
  by_cases hr : ∃ b : CactusBag G I, GoodRoot b
  · exact Or.inr (Or.inl hr)
  by_cases ht : TriangleBags G I
  · exact Or.inr (Or.inr ht)
  left
  obtain ⟨b, hb⟩ := Classical.not_forall.mp ht
  let J := InsideGraph G I
  obtain hsing | ⟨k, he⟩ := core_bag_is_cycle (G := J) h.core b
  · exact (hb (Or.inl hsing)).elim
  have qualifies : 0 < k ∨ BagSpoke b := by
    by_cases hk : k = 0
    · subst k
      exact Or.inr (by by_contra hn; exact hb (Or.inr ⟨he, hn⟩))
    · exact Or.inl (Nat.pos_of_ne_zero hk)
  have hnone : ¬∃ c, (bridgeTree J).Adj b c := fun hn => hr ⟨b, hn, k, he, qualifies⟩
  have facts := bridge_tree_facts (G := J) h.connected
  have hall (c : CactusBag G I) : c = b := by
    by_contra hne
    obtain ⟨p⟩ := facts.tree.connected b c
    exact hnone ⟨p.snd, p.adj_snd (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hne))⟩
  have hsurj : Function.Surjective (Subtype.val : b.supp → ↥(Iᶜ : Set V)) := fun v =>
    ⟨⟨v, hall (bagOf J v)⟩, rfl⟩
  let iso : (bridgeCore J).induce b.supp ≃g J :=
    { toEquiv := Equiv.ofBijective Subtype.val ⟨Subtype.coe_injective, hsurj⟩
      map_rel_iff' := by
        intro x y
        change J.Adj x.val y.val ↔ (bridgeCore J).Adj x.val y.val
        exact ⟨fun hadj => facts.internal hadj (x.property.trans y.property.symm),
          fun hadj => (J.deleteEdges_le _) hadj⟩ }
  obtain ⟨numbering⟩ := he
  exact ⟨k, ⟨numbering.trans iso⟩⟩

end SubcubicLocallyIrregular
