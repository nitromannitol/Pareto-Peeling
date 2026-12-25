import ParetoPeeling.Steps.Sec3.HammersleySources
import ParetoPeeling.Steps.Sec3.HammersleyFlux

/-! # Flux with boundary sources

The number of particles below a cutoff changes by the number of arrivals
from updates and the number of effective source insertions below the cutoff.
-/

namespace ParetoPeeling

/-- Arrivals from ordinary updates, with the configuration taken immediately
before each update. -/
noncomputable def hammersleyEventFlux {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleyEvent α)) (r : α) : ℕ := by
  classical
  exact match events with
  | [] => 0
  | .update x :: es =>
      (if x ≤ r ∧ ¬ ∃ y ∈ A, x < y ∧ y ≤ r then 1 else 0) +
        hammersleyEventFlux (hammersleyUpdate A x) es r
  | .source x :: es => hammersleyEventFlux (insert x A) es r

/-- Effective source insertions at or below a cutoff. Repeated insertions at
an occupied position do not add a particle. -/
noncomputable def hammersleySourceArrivals {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleyEvent α)) (r : α) : ℕ := by
  classical
  exact match events with
  | [] => 0
  | .update x :: es => hammersleySourceArrivals (hammersleyUpdate A x) es r
  | .source x :: es => (if x ≤ r ∧ x ∉ A then 1 else 0) +
      hammersleySourceArrivals (insert x A) es r

/-- The count after a source insertion equals the previous count plus the
indicator that the source is below the cutoff and was unoccupied. -/
theorem card_filter_le_insert_eq {α : Type} [LinearOrder α]
    (A : Finset α) (x r : α) :
    ((insert x A).filter (fun y => y ≤ r)).card =
      (A.filter (fun y => y ≤ r)).card + if x ≤ r ∧ x ∉ A then 1 else 0 := by
  classical
  by_cases hxr : x ≤ r
  · by_cases hxA : x ∈ A
    · have hi : insert x A = A := Finset.insert_eq_of_mem hxA
      simp [hi, hxA]
    · have hx : x ∉ A.filter (fun y => y ≤ r) := by simp [hxA]
      rw [Finset.filter_insert, if_pos hxr, Finset.card_insert_of_notMem hx]
      simp [hxr, hxA]
  · rw [Finset.filter_insert, if_neg hxr]
    simp [hxr]

/-- Conservation of particles below a cutoff for updates and sources. -/
theorem card_hammersleyEventEvolve_filter_le_eq {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleyEvent α)) (r : α)
    (hfresh : HammersleyEventsFresh A events) :
    ((hammersleyEventEvolve A events).filter (fun y => y ≤ r)).card =
      (A.filter (fun y => y ≤ r)).card + hammersleyEventFlux A events r +
        hammersleySourceArrivals A events r := by
  classical
  induction events generalizing A with
  | nil => simp [hammersleyEventEvolve, hammersleyEventFlux, hammersleySourceArrivals]
  | cons e es ih =>
    cases e with
    | update x =>
      have h := ih (hammersleyUpdate A x) hfresh.2
      have hstep := card_hammersleyUpdate_filter_le_eq A x r hfresh.1
      simp only [hammersleyEventEvolve, List.foldl_cons, HammersleyEvent.apply,
        hammersleyEventFlux, hammersleySourceArrivals] at h ⊢
      omega
    | source x =>
      have h := ih (insert x A) hfresh
      have hstep := card_filter_le_insert_eq A x r
      simp only [hammersleyEventEvolve, List.foldl_cons, HammersleyEvent.apply,
        hammersleyEventFlux, hammersleySourceArrivals] at h ⊢
      omega

/-- Conservation in an interval, including arrivals from boundary sources. -/
theorem card_hammersleyEventEvolve_interval_add_flux {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleyEvent α)) (l r : α) (hlr : l ≤ r)
    (hfresh : HammersleyEventsFresh A events) :
    ((hammersleyEventEvolve A events).filter (fun y => l < y ∧ y ≤ r)).card +
        hammersleyEventFlux A events l + hammersleySourceArrivals A events l =
      (A.filter (fun y => l < y ∧ y ≤ r)).card +
        hammersleyEventFlux A events r + hammersleySourceArrivals A events r := by
  classical
  have hsplit (B : Finset α) :
      (B.filter (fun y => y ≤ r)).card =
        (B.filter (fun y => y ≤ l)).card +
          (B.filter (fun y => l < y ∧ y ≤ r)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := B.filter (fun y => y ≤ r))
      (fun y => y ≤ l)
    have hleft : (B.filter (fun y => y ≤ r)).filter (fun y => y ≤ l) =
        B.filter (fun y => y ≤ l) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlr⟩, h.2⟩⟩
    have hright : (B.filter (fun y => y ≤ r)).filter (fun y => ¬ y ≤ l) =
        B.filter (fun y => l < y ∧ y ≤ r) := by
      ext y
      simp only [Finset.mem_filter, not_le]
      tauto
    rw [hleft, hright] at h
    exact h.symm
  have hl := card_hammersleyEventEvolve_filter_le_eq A events l hfresh
  have hr := card_hammersleyEventEvolve_filter_le_eq A events r hfresh
  rw [hsplit (hammersleyEventEvolve A events), hsplit A] at hr
  omega

end ParetoPeeling
