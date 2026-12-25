import ParetoPeeling.Steps.Sec3.HammersleySecondClassOrder
import ParetoPeeling.Steps.Sec3.HammersleyHalfLine

/-! # Restriction of Hammersley sink evolutions

A sink-driven particle evolution on a left ray depends only on the initial
particles and updates on that ray, together with all sink events.
-/

namespace ParetoPeeling

/-- An update is retained on a left ray when its location lies there;
a boundary sink is retained at every cutoff. -/
def HammersleySinkEvent.within {α : Type} [LinearOrder α] (r : α) : HammersleySinkEvent α → Bool
  | .update x => decide (x ≤ r)
  | .sink => true

/-- Restriction to a left ray commutes with finite sink evolution. -/
theorem hammersleySinkEvolve_filter_le {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (r : α) :
    (hammersleySinkEvolve A events).filter (fun y => y ≤ r) =
      hammersleySinkEvolve (A.filter (fun y => y ≤ r)) (events.filter (HammersleySinkEvent.within r)) := by
  classical
  induction events generalizing A with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | update x =>
      change (hammersleySinkEvolve (hammersleyUpdate A x) es).filter (fun y => y ≤ r) = _
      rw [ih, hammersleyUpdate_filter_le]
      by_cases hx : x ≤ r
      · simp only [List.filter_cons, HammersleySinkEvent.within, decide_eq_true_eq, if_pos hx,
          hammersleySinkEvolve, List.foldl_cons, HammersleySinkEvent.apply]
      · simp only [List.filter_cons, HammersleySinkEvent.within, decide_eq_true_eq, if_neg hx]
    | sink =>
      change (hammersleySinkEvolve (hammersleySink A) es).filter (fun y => y ≤ r) = _
      rw [ih, hammersleySink_filter_le]
      rfl

/-- A finite sink evolution started from particles on a left ray remains
on that ray when every retained update lies on the ray. -/
theorem hammersleySinkEvolve_le_of_bound {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (r : α)
    (hA : ∀ x ∈ A, x ≤ r)
    (hevents : ∀ x ∈ hammersleySinkUpdates events, x ≤ r) :
    ∀ x ∈ hammersleySinkEvolve A events, x ≤ r := by
  induction events generalizing A with
  | nil => exact hA
  | cons e es ih =>
    cases e with
    | update x =>
      have hx : x ≤ r := hevents x (by simp [hammersleySinkUpdates])
      have hA' : ∀ y ∈ hammersleyUpdate A x, y ≤ r := by
        intro y hy
        rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert A x hy) with rfl | hyA
        · exact hx
        · exact hA y hyA
      exact ih _ hA' (fun y hy => hevents y (by simp [hammersleySinkUpdates, hy]))
    | sink =>
      exact ih _ (fun y hy => hA y (hammersleySink_subset A hy)) hevents

/-- Updates retained at a cutoff all lie in its left ray. -/
theorem hammersleySinkUpdates_filter_within_le {α : Type} [LinearOrder α]
    (events : List (HammersleySinkEvent α)) (r : α) :
    ∀ x ∈ hammersleySinkUpdates (events.filter (HammersleySinkEvent.within r)), x ≤ r := by
  induction events with
  | nil => simp [hammersleySinkUpdates]
  | cons e es ih =>
    cases e with
    | update x =>
      by_cases hx : x ≤ r
      · simp only [List.filter_cons, HammersleySinkEvent.within, decide_eq_true_eq, if_pos hx,
          hammersleySinkUpdates, List.mem_cons]
        intro y hy
        rcases hy with rfl | hy
        · exact hx
        · exact ih y hy
      · simp only [List.filter_cons, HammersleySinkEvent.within, decide_eq_true_eq, if_neg hx]
        exact ih
    | sink =>
      simpa only [List.filter_cons, HammersleySinkEvent.within, Bool.true_eq, ↓reduceIte,
        hammersleySinkUpdates] using ih

/-- A sink evolution truncated to one left ray. -/
noncomputable def hammersleySinkTruncatedEvolve {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (events : List (HammersleySinkEvent α)) (r : α) : Finset α :=
  hammersleySinkEvolve (hA r).toFinset (events.filter (HammersleySinkEvent.within r))

/-- Truncated sink evolutions agree when a larger cutoff is restricted to a
smaller one. -/
theorem hammersleySinkTruncatedEvolve_filter_le {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (events : List (HammersleySinkEvent α))
    {r s : α} (hrs : r ≤ s) :
    (hammersleySinkTruncatedEvolve A hA events s).filter (fun x => x ≤ r) =
      hammersleySinkTruncatedEvolve A hA events r := by
  classical
  unfold hammersleySinkTruncatedEvolve
  rw [hammersleySinkEvolve_filter_le]
  have hinit : (hA s).toFinset.filter (fun x => x ≤ r) = (hA r).toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨⟨hx, _⟩, hxr⟩
      exact ⟨hx, hxr⟩
    · rintro ⟨hx, hxr⟩
      exact ⟨⟨hx, hxr.trans hrs⟩, hxr⟩
  rw [hinit, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e he
  cases e with
  | update x =>
    by_cases hx : x ≤ r
    · simp [HammersleySinkEvent.within, hx, hx.trans hrs]
    · simp [HammersleySinkEvent.within, hx]
  | sink => simp [HammersleySinkEvent.within]

/-- The sink-driven half-line evolution after finitely many events. -/
noncomputable def hammersleySinkHalfLineEvolve {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (events : List (HammersleySinkEvent α)) : Set α :=
  {x | x ∈ hammersleySinkTruncatedEvolve A hA events x}

/-- On each left ray, the half-line sink evolution equals the corresponding
finite truncated evolution. -/
theorem hammersleySinkHalfLineEvolve_inter_Iic {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (events : List (HammersleySinkEvent α)) (r : α) :
    hammersleySinkHalfLineEvolve A hA events ∩ Set.Iic r =
      (hammersleySinkTruncatedEvolve A hA events r : Set α) := by
  classical
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_setOf_eq, hammersleySinkHalfLineEvolve,
    Finset.mem_coe]
  constructor
  · rintro ⟨hx, hxr⟩
    have h := hammersleySinkTruncatedEvolve_filter_le A hA events hxr
    have hx' : x ∈ (hammersleySinkTruncatedEvolve A hA events r).filter (fun y => y ≤ x) := by
      rw [h]
      exact hx
    exact (Finset.mem_filter.mp hx').1
  · intro hx
    have hbound : x ≤ r := by
      have hm : x ∈ hammersleySinkEvolve (hA r).toFinset
          (events.filter (HammersleySinkEvent.within r)) := hx
      apply hammersleySinkEvolve_le_of_bound (hA r).toFinset
        (events.filter (HammersleySinkEvent.within r)) r _ _ x hm
      · intro y hy
        have hy' : y ∈ A ∩ Set.Iic r := by simpa using hy
        exact hy'.2
      · exact hammersleySinkUpdates_filter_within_le events r
    have h := hammersleySinkTruncatedEvolve_filter_le A hA events hbound
    refine ⟨?_, hbound⟩
    rw [← h]
    exact Finset.mem_filter.mpr ⟨hx, le_rfl⟩

/-- A finite sink evolution preserves left local finiteness. -/
theorem hammersleySinkHalfLineEvolve_leftFinite {α : Type} [LinearOrder α]
    (A : Set α) (hA : HammersleyLeftFinite A) (events : List (HammersleySinkEvent α)) :
    HammersleyLeftFinite (hammersleySinkHalfLineEvolve A hA events) := by
  intro r
  rw [hammersleySinkHalfLineEvolve_inter_Iic]
  exact (hammersleySinkTruncatedEvolve A hA events r).finite_toSet

end ParetoPeeling
