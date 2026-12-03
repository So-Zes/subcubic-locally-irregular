import SubcubicLocallyIrregular.Ports.PortModel

/-!
# Recovering the row of a vertex

An injective enumeration of all its neighbours gives an incidence row when each port
multiplicity equals the count of its hue in the enumeration. See Section 5 of the paper.
-/

namespace SubcubicLocallyIrregular.Ports

/-- A port for every neighbour, with each port's multiplicity equal to the number of edges of
its hue at this vertex. -/
structure StarRow {V : Type*} (G : SimpleGraph V) (u : V) where
  get : V → Port
  count : ∀ v, G.Adj u v → (get v).extra.val + 1 =
    {w | G.Adj u w ∧ (get w).hue = (get v).hue}.ncard

/-- Install a finite enumeration of the complete star, transporting its
colour counts through the injective list of neighbours. -/
theorem star_row_of_ports {V W : Type*} [Finite W] {G : SimpleGraph V} {u : V}
    (e : W ↪ V) (he : ∀ v, G.Adj u v ↔ v ∈ Set.range e) (p : W → Port)
    (hp : ∀ i, (p i).extra.val + 1 = {j | (p j).hue = (p i).hue}.ncard) :
    ∃ row : StarRow G u, ∀ i, row.get (e i) = p i := by
  classical
  let get (v : V) := if h : ∃ i, e i = v then p h.choose else ⟨0, 0⟩
  have hget (i : W) : get (e i) = p i := by
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [get, dite_eq_left h, e.injective h.choose_spec]
  refine ⟨⟨get, ?_⟩, hget⟩
  intro v hv
  obtain ⟨i, rfl⟩ := (he v).mp hv
  have himage : {w | G.Adj u w ∧ (get w).hue = (get (e i)).hue} =
      e '' {j | (p j).hue = (p i).hue} := by
    ext w
    constructor
    · rintro ⟨hw, hc⟩
      obtain ⟨j, rfl⟩ := (he w).mp hw
      exact ⟨j, by simpa only [Set.mem_ofPred_eq, hget] using hc, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(he _).mpr ⟨j, rfl⟩, by simpa only [Set.mem_ofPred_eq, hget] using hj⟩
  rw [himage, Set.ncard_image_of_injective _ e.injective, hget]
  exact hp i

end SubcubicLocallyIrregular.Ports
