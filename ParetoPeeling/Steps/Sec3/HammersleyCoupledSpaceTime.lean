import ParetoPeeling.Steps.Sec3.HammersleyThinnedSinks
import ParetoPeeling.Steps.Sec3.HammersleySinkSpaceTime

/-! # Coupled Hammersley clouds with thinned sinks

A common marked space-time cloud drives two ordered Hammersley evolutions.
Both finite-cutoff evolutions are consistent under spatial restriction.
-/

namespace ParetoPeeling

/-- The marks `-1` and `-2` denote shared and lower-only sinks. -/
noncomputable def hammersleyCoupledEventOfMark (x : ℝ) : HammersleyCoupledEvent ℝ :=
  if x = -2 then .lowerSink else if x = -1 then .sharedSink else .update x

/-- Both kinds of sinks are retained at each cutoff; an update is retained
when its location lies on the left ray. -/
noncomputable def HammersleyCoupledEvent.within (r : ℝ) : HammersleyCoupledEvent ℝ → Bool
  | .update x => decide (x ≤ r)
  | .sharedSink => true
  | .lowerSink => true

/-- The common chronologically ordered event list at a cutoff. -/
noncomputable def hammersleyCoupledCloudEvents {α : Type} [LinearOrder α]
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) : List (HammersleyCoupledEvent ℝ) :=
  (hammersleyOrderedUpdates E hE hties r).map (fun p => hammersleyCoupledEventOfMark p.2)

/-- The common event list restricts consistently between nonnegative cutoffs. -/
theorem hammersleyCoupledCloudEvents_filter {α : Type} [LinearOrder α]
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    (hammersleyCoupledCloudEvents E hE hties s).filter (HammersleyCoupledEvent.within r) =
      hammersleyCoupledCloudEvents E hE hties r := by
  classical
  unfold hammersleyCoupledCloudEvents
  rw [List.filter_map]
  have hfilter : (hammersleyOrderedUpdates E hE hties s).filter
      (fun p => HammersleyCoupledEvent.within r (hammersleyCoupledEventOfMark p.2)) =
      (hammersleyOrderedUpdates E hE hties s).filter (fun p => decide (p.2 ≤ r)) := by
    apply List.filter_congr
    intro p hp
    by_cases h2 : p.2 = -2
    · simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.within, h2,
        show (-2 : ℝ) ≤ r by linarith]
    · by_cases h1 : p.2 = -1
      · simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.within, h1,
          show (-1 : ℝ) ≤ r by linarith]
      · simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.within, h2, h1]
  change ((hammersleyOrderedUpdates E hE hties s).filter
    (fun p => HammersleyCoupledEvent.within r (hammersleyCoupledEventOfMark p.2))).map
      (fun p => hammersleyCoupledEventOfMark p.2) = _
  rw [hfilter, hammersleyOrderedUpdates_filter E hE hties hrs]

/-- Projecting to the lower process commutes with left-ray restriction. -/
theorem hammersleyCoupledEvents_lower_filter
    (events : List (HammersleyCoupledEvent ℝ)) (r : ℝ) :
    (events.map HammersleyCoupledEvent.lower).filter (HammersleySinkEvent.within r) =
      (events.filter (HammersleyCoupledEvent.within r)).map HammersleyCoupledEvent.lower := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | update x => by_cases hx : x ≤ r <;>
      simp [HammersleyCoupledEvent.lower, HammersleyCoupledEvent.within,
        HammersleySinkEvent.within, hx, ih]
    | sharedSink => simp [HammersleyCoupledEvent.lower, HammersleyCoupledEvent.within,
        HammersleySinkEvent.within, ih]
    | lowerSink => simp [HammersleyCoupledEvent.lower, HammersleyCoupledEvent.within,
        HammersleySinkEvent.within, ih]

/-- Projecting to the upper process commutes with left-ray restriction. -/
theorem hammersleyCoupledEvents_upper_filter
    (events : List (HammersleyCoupledEvent ℝ)) (r : ℝ) :
    (events.filterMap HammersleyCoupledEvent.upper).filter (HammersleySinkEvent.within r) =
      (events.filter (HammersleyCoupledEvent.within r)).filterMap HammersleyCoupledEvent.upper := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | update x => by_cases hx : x ≤ r <;>
      simp [HammersleyCoupledEvent.upper, HammersleyCoupledEvent.within,
        HammersleySinkEvent.within, hx] at ih ⊢ <;> exact ih
    | sharedSink =>
      simp [HammersleyCoupledEvent.upper, HammersleyCoupledEvent.within,
        HammersleySinkEvent.within] at ih ⊢
      exact ih
    | lowerSink =>
      simp [HammersleyCoupledEvent.upper, HammersleyCoupledEvent.within] at ih ⊢
      exact ih

/-- The lower process at a finite cutoff. -/
noncomputable def hammersleyCoupledCloudLower {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) : Finset ℝ :=
  hammersleySinkEvolve (hA r).toFinset
    ((hammersleyCoupledCloudEvents E hE hties r).map HammersleyCoupledEvent.lower)

/-- The upper process at a finite cutoff, with the lower-only sinks omitted. -/
noncomputable def hammersleyCoupledCloudUpper {α : Type} [LinearOrder α]
    (B : Set ℝ) (hB : HammersleyLeftFinite B) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) : Finset ℝ :=
  hammersleySinkEvolve (hB r).toFinset
    ((hammersleyCoupledCloudEvents E hE hties r).filterMap HammersleyCoupledEvent.upper)

/-- Coupled cloud truncations remain nested. -/
theorem hammersleyCoupledCloud_mono {α : Type} [LinearOrder α]
    (A B : Set ℝ) (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B) (hAB : A ⊆ B)
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) :
    hammersleyCoupledCloudLower A hA E hE hties r ⊆
      hammersleyCoupledCloudUpper B hB E hE hties r := by
  apply hammersley_thinnedSink_evolve_mono
  intro x hx
  have hx' : x ∈ A ∩ Set.Iic r := by simpa using hx
  simpa using (show x ∈ B ∩ Set.Iic r from ⟨hAB hx'.1, hx'.2⟩)

private theorem leftFinite_toFinset_filter (A : Set ℝ) (hA : HammersleyLeftFinite A)
    {r s : ℝ} (hrs : r ≤ s) :
    (hA s).toFinset.filter (fun x => x ≤ r) = (hA r).toFinset := by
  classical
  ext x
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
  constructor
  · rintro ⟨⟨hx, _⟩, hxr⟩
    exact ⟨hx, hxr⟩
  · rintro ⟨hx, hxr⟩
    exact ⟨⟨hx, hxr.trans hrs⟩, hxr⟩

/-- The lower coupled evolution is consistent between nonnegative cutoffs. -/
theorem hammersleyCoupledCloudLower_filter {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    (hammersleyCoupledCloudLower A hA E hE hties s).filter (fun x => x ≤ r) =
      hammersleyCoupledCloudLower A hA E hE hties r := by
  unfold hammersleyCoupledCloudLower
  rw [hammersleySinkEvolve_filter_le, leftFinite_toFinset_filter A hA hrs,
    hammersleyCoupledEvents_lower_filter, hammersleyCoupledCloudEvents_filter E hE hties hr hrs]

/-- The upper coupled evolution is consistent between nonnegative cutoffs. -/
theorem hammersleyCoupledCloudUpper_filter {α : Type} [LinearOrder α]
    (B : Set ℝ) (hB : HammersleyLeftFinite B) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    (hammersleyCoupledCloudUpper B hB E hE hties s).filter (fun x => x ≤ r) =
      hammersleyCoupledCloudUpper B hB E hE hties r := by
  unfold hammersleyCoupledCloudUpper
  rw [hammersleySinkEvolve_filter_le, leftFinite_toFinset_filter B hB hrs,
    hammersleyCoupledEvents_upper_filter, hammersleyCoupledCloudEvents_filter E hE hties hr hrs]

/-- Every event in the cutoff list is retained at that cutoff. -/
theorem hammersleyCoupledCloudEvents_within {α : Type} [LinearOrder α]
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) :
    ∀ e ∈ hammersleyCoupledCloudEvents E hE hties r, HammersleyCoupledEvent.within r e = true := by
  classical
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  have hpr := ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).2
  by_cases h2 : p.2 = -2
  · simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.within, h2]
  · by_cases h1 : p.2 = -1
    · simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.within, h1]
    · simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.within, h2, h1, hpr]

/-- The lower truncated configuration contains no particle beyond its cutoff. -/
theorem hammersleyCoupledCloudLower_le {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) :
    ∀ x ∈ hammersleyCoupledCloudLower A hA E hE hties r, x ≤ r := by
  classical
  let events := hammersleyCoupledCloudEvents E hE hties r
  have hf : events.filter (HammersleyCoupledEvent.within r) = events := by
    apply List.filter_eq_self.mpr
    exact hammersleyCoupledCloudEvents_within E hE hties r
  have hfilter : (events.map HammersleyCoupledEvent.lower).filter (HammersleySinkEvent.within r) =
      events.map HammersleyCoupledEvent.lower := by rw [hammersleyCoupledEvents_lower_filter, hf]
  have hinit : (hA r).toFinset.filter (fun x => x ≤ r) = (hA r).toFinset := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have hx' : x ∈ A ∩ Set.Iic r := by simpa using hx
    exact hx'.2
  have heq := hammersleySinkEvolve_filter_le (hA r).toFinset
    (events.map HammersleyCoupledEvent.lower) r
  rw [hfilter, hinit] at heq
  intro x hx
  have hx' : x ∈ (hammersleyCoupledCloudLower A hA E hE hties r).filter (fun y => y ≤ r) := by
    rw [show (hammersleyCoupledCloudLower A hA E hE hties r).filter (fun y => y ≤ r) =
      hammersleyCoupledCloudLower A hA E hE hties r from heq]
    exact hx
  exact (Finset.mem_filter.mp hx').2

/-- The upper truncated configuration contains no particle beyond its cutoff. -/
theorem hammersleyCoupledCloudUpper_le {α : Type} [LinearOrder α]
    (B : Set ℝ) (hB : HammersleyLeftFinite B) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) :
    ∀ x ∈ hammersleyCoupledCloudUpper B hB E hE hties r, x ≤ r := by
  classical
  let events := hammersleyCoupledCloudEvents E hE hties r
  have hf : events.filter (HammersleyCoupledEvent.within r) = events := by
    apply List.filter_eq_self.mpr
    exact hammersleyCoupledCloudEvents_within E hE hties r
  have hfilter : (events.filterMap HammersleyCoupledEvent.upper).filter (HammersleySinkEvent.within r) =
      events.filterMap HammersleyCoupledEvent.upper := by rw [hammersleyCoupledEvents_upper_filter, hf]
  have hinit : (hB r).toFinset.filter (fun x => x ≤ r) = (hB r).toFinset := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have hx' : x ∈ B ∩ Set.Iic r := by simpa using hx
    exact hx'.2
  have heq := hammersleySinkEvolve_filter_le (hB r).toFinset
    (events.filterMap HammersleyCoupledEvent.upper) r
  rw [hfilter, hinit] at heq
  intro x hx
  have hx' : x ∈ (hammersleyCoupledCloudUpper B hB E hE hties r).filter (fun y => y ≤ r) := by
    rw [show (hammersleyCoupledCloudUpper B hB E hE hties r).filter (fun y => y ≤ r) =
      hammersleyCoupledCloudUpper B hB E hE hties r from heq]
    exact hx
  exact (Finset.mem_filter.mp hx').2

end ParetoPeeling
