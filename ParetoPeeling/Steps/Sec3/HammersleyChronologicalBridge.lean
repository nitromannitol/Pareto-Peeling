import ParetoPeeling.Steps.Sec3.HammersleyChronologicalPointList

/-! # Chronological configuration and sample evolution

The measurable configuration evolution agrees with the chronological
sample evolution when event times are distinct.
-/

namespace ParetoPeeling

/-- Decode a marked event as the same sink or update used by the sampled
construction, provided update locations do not equal the sink mark. -/
theorem hammersleyEventData_markedPoint (t : ℝ) (e : Bool × ℝ)
    (h : e.1 = true → e.2 ≠ -1) :
    hammersleyEventOfData (hammersleyEventData (hammersleyMarkedPoint (t, e))) =
      hammersleyEventOfData e := by
  rcases e with ⟨b, x⟩
  cases b with
  | false => simp [hammersleyEventData, hammersleyMarkedPoint, hammersleyEventOfData]
  | true =>
    have hx : x ≠ -1 := h rfl
    simp [hammersleyEventData, hammersleyMarkedPoint, hammersleyEventOfData, hx]

/-- Configuration evolution is finite sink evolution through the sorted
planar points. -/
theorem hammersleyConfigurationChronologicalEvolve_points
    (A : FinitePointConfiguration ℝ) (E : FinitePointConfiguration Plane) :
    (hammersleyConfigurationChronologicalEvolve A E).points =
      hammersleySinkEvolve A.points ((hammersleyChronologicalPointList
        (fun i : Fin E.points.card => E.planarPointAt i)).map
          (fun z => hammersleyEventOfData (hammersleyEventData z))) := by
  change (hammersleyEventPrefix A (fun i => hammersleyConfigurationData E
    (chronologicalSampleOrder E.points.card (hammersleyConfigurationTimes E) i)) E.points.card).points = _
  rw [hammersleyEventPrefix_chronological_points]
  congr 1
  simp only [hammersleyChronologicalEvents, hammersleyChronologicalPointList, List.map_ofFn]
  rfl

/-- Sorted sampled data and sorted encoded points produce the same list of
sink and update events. -/
theorem hammersleyChronologicalEvents_marked (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ)
    (hmark : ∀ i : Fin n, (events i).1 = true → (events i).2 ≠ -1) :
    (hammersleyChronologicalEvents n times events).map (fun e => hammersleyEventOfData e.2) =
      (hammersleyChronologicalPointList
        (fun i : Fin n => hammersleyMarkedPoint (times i, events i))).map
          (fun z => hammersleyEventOfData (hammersleyEventData z)) := by
  simp only [hammersleyChronologicalEvents, hammersleyChronologicalPointList, List.map_ofFn]
  congr 1
  funext i
  let σ := Tuple.sort (fun j : Fin n => times j)
  have htime : (fun j : Fin n => (hammersleyMarkedPoint (times j, events j)) 0) =
      (fun j : Fin n => times j) := by
    funext j
    rfl
  rw [htime]
  exact (hammersleyEventData_markedPoint (times (σ i)) (events (σ i)) (hmark (σ i))).symm

/-- A finite configuration and an enumeration of its time-distinct marked
points yield the same chronological particle evolution. -/
theorem hammersleyConfigurationChronologicalEvolve_eq_sampled
    (A : FinitePointConfiguration ℝ) (E : FinitePointConfiguration Plane)
    (n : ℕ) (times : ℕ → ℝ) (events : ℕ → Bool × ℝ)
    (htimes : Function.Injective (fun i : Fin n => times i))
    (hmark : ∀ i : Fin n, (events i).1 = true → (events i).2 ≠ -1)
    (hmem : ∀ z, z ∈ E.points ↔ ∃ i : Fin n, hammersleyMarkedPoint (times i, events i) = z) :
    hammersleyConfigurationChronologicalEvolve A E =
      hammersleyEventPrefix A (fun i => events (chronologicalSampleOrder n times i)) n := by
  let f : Fin E.points.card → Plane := fun i => E.planarPointAt i
  let g : Fin n → Plane := fun i => hammersleyMarkedPoint (times i, events i)
  have hg : Function.Injective (fun i => (g i) 0) := by
    intro i j hij
    apply htimes
    exact hij
  have hpointtime : ∀ x ∈ E.points, ∀ y ∈ E.points, x 0 = y 0 → x = y := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := (hmem x).mp hx
    obtain ⟨j, hj⟩ := (hmem y).mp hy
    have hij : i = j := hg (by
      change (hammersleyMarkedPoint (times i, events i)) 0 =
        (hammersleyMarkedPoint (times j, events j)) 0
      rw [hi, hj]
      exact hxy)
    rw [← hi, ← hj, hij]
  have hf : Function.Injective (fun i => (f i) 0) := by
    intro i j hij
    apply E.planarPointAt_injective
    exact hpointtime (f i) (E.planarPointAt_mem i.isLt) (f j) (E.planarPointAt_mem j.isLt) hij
  have hsame : ∀ z, (∃ i, f i = z) ↔ ∃ j, g j = z := by
    intro z
    rw [← hmem z]
    constructor
    · rintro ⟨i, rfl⟩
      exact E.planarPointAt_mem i.isLt
    · intro hz
      obtain ⟨i, hi, he⟩ := E.exists_planarPointAt z hz
      exact ⟨⟨i, hi⟩, he⟩
  have hlist := hammersleyChronologicalPointList_eq f g hf hg hsame
  have hp : (hammersleyConfigurationChronologicalEvolve A E).points =
      (hammersleyEventPrefix A (fun i => events (chronologicalSampleOrder n times i)) n).points := by
    rw [hammersleyConfigurationChronologicalEvolve_points,
      hammersleyEventPrefix_chronological_points, hammersleyChronologicalEvents_marked n times events hmark]
    exact congrArg (fun xs => hammersleySinkEvolve A.points
      (xs.map fun z => hammersleyEventOfData (hammersleyEventData z))) hlist
  cases hleft : hammersleyConfigurationChronologicalEvolve A E with
  | mk left =>
    cases hright : hammersleyEventPrefix A (fun i => events (chronologicalSampleOrder n times i)) n with
    | mk right =>
      simp only [hleft, hright] at hp ⊢
      cases hp
      rfl

end ParetoPeeling
