import ParetoPeeling.Defs.Plane
import ParetoPeeling.Steps.Sec3.HammersleySinkRestriction
import ParetoPeeling.Steps.Sec3.HammersleySpaceTime

/-! # Locally finite Hammersley clouds with sinks

A boundary sink is encoded by spatial coordinate `-1`. Restriction to
nonnegative cutoffs retains all sinks and makes the finite chronological
particle evolutions consistent.
-/

namespace ParetoPeeling

/-- The spatial mark `-1` denotes a boundary sink; other marks are updates. -/
noncomputable def hammersleyMarkedSinkEvent (x : ℝ) : HammersleySinkEvent ℝ :=
  if x = -1 then .sink else .update x

/-- The event list obtained from a space-time cloud at a finite cutoff. -/
noncomputable def hammersleySinkCloudEvents {α : Type} [LinearOrder α]
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) : List (HammersleySinkEvent ℝ) :=
  (hammersleyOrderedUpdates E hE hties r).map (fun p => hammersleyMarkedSinkEvent p.2)

/-- The finite particle configuration of a sink cloud at a cutoff. -/
noncomputable def hammersleySinkCloudTruncated {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) : Finset ℝ :=
  hammersleySinkEvolve (hA r).toFinset (hammersleySinkCloudEvents E hE hties r)

/-- Restricting the chronological sink-cloud list agrees with forming it at
the smaller nonnegative cutoff. -/
theorem hammersleySinkCloudEvents_filter {α : Type} [LinearOrder α]
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    (hammersleySinkCloudEvents E hE hties s).filter (HammersleySinkEvent.within r) =
      hammersleySinkCloudEvents E hE hties r := by
  classical
  unfold hammersleySinkCloudEvents
  rw [List.filter_map]
  have hfilter : (hammersleyOrderedUpdates E hE hties s).filter
      (fun p => HammersleySinkEvent.within r (hammersleyMarkedSinkEvent p.2)) =
      (hammersleyOrderedUpdates E hE hties s).filter (fun p => decide (p.2 ≤ r)) := by
    apply List.filter_congr
    intro p hp
    by_cases hp' : p.2 = -1
    · simp [hammersleyMarkedSinkEvent, HammersleySinkEvent.within, hp', show (-1 : ℝ) ≤ r by linarith]
    · simp [hammersleyMarkedSinkEvent, HammersleySinkEvent.within, hp']
  change ((hammersleyOrderedUpdates E hE hties s).filter
    (fun p => HammersleySinkEvent.within r (hammersleyMarkedSinkEvent p.2))).map
      (fun p => hammersleyMarkedSinkEvent p.2) = _
  rw [hfilter, hammersleyOrderedUpdates_filter E hE hties hrs]

/-- Sink-cloud truncations are consistent on nonnegative cutoffs. -/
theorem hammersleySinkCloudTruncated_filter {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    (hammersleySinkCloudTruncated A hA E hE hties s).filter (fun x => x ≤ r) =
      hammersleySinkCloudTruncated A hA E hE hties r := by
  classical
  unfold hammersleySinkCloudTruncated
  rw [hammersleySinkEvolve_filter_le, hammersleySinkCloudEvents_filter E hE hties hr hrs]
  have hinit : (hA s).toFinset.filter (fun x => x ≤ r) = (hA r).toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨⟨hx, _⟩, hxr⟩
      exact ⟨hx, hxr⟩
    · rintro ⟨hx, hxr⟩
      exact ⟨⟨hx, hxr.trans hrs⟩, hxr⟩
  rw [hinit]

/-- Updates retained by a sink cloud lie below its cutoff. -/
theorem hammersleySinkCloudUpdates_le {α : Type} [LinearOrder α]
    (E : Set (α × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : ℝ) :
    ∀ x ∈ hammersleySinkUpdates (hammersleySinkCloudEvents E hE hties r), x ≤ r := by
  classical
  intro x hx
  have hmem : HammersleySinkEvent.update x ∈ hammersleySinkCloudEvents E hE hties r := by
    unfold hammersleySinkCloudEvents at hx ⊢
    generalize (hammersleyOrderedUpdates E hE hties r).map
      (fun p => hammersleyMarkedSinkEvent p.2) = events at hx ⊢
    induction events with
    | nil => simp [hammersleySinkUpdates] at hx
    | cons e es ih =>
      cases e with
      | update y =>
        simp only [hammersleySinkUpdates, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hx)
      | sink => exact List.mem_cons_of_mem _ (ih hx)
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem
  have hpr := ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).2
  by_cases hp' : p.2 = -1
  · simp [hammersleyMarkedSinkEvent, hp'] at heq
  · simp [hammersleyMarkedSinkEvent, hp'] at heq
    simpa [heq] using hpr

/-- A locally finite sink cloud evolves a left-finite particle set. The
cutoff `max 0 x` retains the sink even at negative spatial positions. -/
noncomputable def hammersleySinkCloudEvolve {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) : Set ℝ :=
  {x | x ∈ hammersleySinkCloudTruncated A hA E hE hties (max 0 x)}

/-- The sink-cloud evolution agrees with its truncation at every nonnegative
cutoff. -/
theorem hammersleySinkCloudEvolve_inter_Iic {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) {r : ℝ} (hr : 0 ≤ r) :
    hammersleySinkCloudEvolve A hA E hE hties ∩ Set.Iic r =
      (hammersleySinkCloudTruncated A hA E hE hties r : Set ℝ) := by
  classical
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_setOf_eq, hammersleySinkCloudEvolve,
    Finset.mem_coe]
  constructor
  · rintro ⟨hx, hxr⟩
    have hmax : max 0 x ≤ r := max_le hr hxr
    have h := hammersleySinkCloudTruncated_filter A hA E hE hties (le_max_left 0 x) hmax
    have hx' : x ∈ (hammersleySinkCloudTruncated A hA E hE hties r).filter
        (fun y => y ≤ max 0 x) := by
      rw [h]
      exact hx
    exact (Finset.mem_filter.mp hx').1
  · intro hx
    have hxr : x ≤ r := by
      apply hammersleySinkEvolve_le_of_bound (hA r).toFinset
        (hammersleySinkCloudEvents E hE hties r) r _ _ x hx
      · intro y hy
        have hy' : y ∈ A ∩ Set.Iic r := by simpa using hy
        exact hy'.2
      · exact hammersleySinkCloudUpdates_le E hE hties r
    have hmax : max 0 x ≤ r := max_le hr hxr
    have h := hammersleySinkCloudTruncated_filter A hA E hE hties (le_max_left 0 x) hmax
    refine ⟨?_, hxr⟩
    rw [← h]
    exact Finset.mem_filter.mpr ⟨hx, le_max_right 0 x⟩

/-- A locally finite sink cloud preserves left local finiteness. -/
theorem hammersleySinkCloudEvolve_leftFinite {α : Type} [LinearOrder α]
    (A : Set ℝ) (hA : HammersleyLeftFinite A) (E : Set (α × ℝ))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) :
    HammersleyLeftFinite (hammersleySinkCloudEvolve A hA E hE hties) := by
  intro r
  by_cases hr : 0 ≤ r
  · rw [hammersleySinkCloudEvolve_inter_Iic A hA E hE hties hr]
    exact (hammersleySinkCloudTruncated A hA E hE hties r).finite_toSet
  · apply ((hammersleySinkCloudTruncated A hA E hE hties 0).finite_toSet).subset
    rw [← hammersleySinkCloudEvolve_inter_Iic A hA E hE hties le_rfl]
    exact Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr (le_of_not_ge hr))

end ParetoPeeling
