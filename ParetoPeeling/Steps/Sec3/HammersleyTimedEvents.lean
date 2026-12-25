import ParetoPeeling.Steps.Sec3.HammersleyEventBridge
import ParetoPeeling.Steps.Sec3.PlanarHammersley

/-! # Time-ordered update and sink events

For a chronological list of marked events, the ordinary update points form
a planar chain problem and their locations drive the sink-free evolution.
-/

namespace ParetoPeeling

/-- The ordinary planar update points in a list of timed event data. -/
noncomputable def hammersleyTimedUpdatePoints (events : List (ℝ × (Bool × ℝ))) : List Plane :=
  (events.filter (fun e => e.2.1)).map (fun e => pt e.1 e.2.2)

/-- Chronological events yield chronologically ordered update points. -/
theorem pairwise_hammersleyTimedUpdatePoints (events : List (ℝ × (Bool × ℝ)))
    (ht : events.Pairwise (fun p q => p.1 < q.1)) :
    (hammersleyTimedUpdatePoints events).Pairwise (fun p q => p 0 < q 0) := by
  unfold hammersleyTimedUpdatePoints
  rw [List.pairwise_map]
  exact ht.sublist List.filter_sublist

/-- The spatial coordinates of the update points are exactly the updates
extracted from the sink-event list. -/
theorem hammersleyTimedUpdatePoints_locations (events : List (ℝ × (Bool × ℝ))) :
    (hammersleyTimedUpdatePoints events).map (fun z => z 1) =
      hammersleySinkUpdates (events.map (fun e => hammersleyEventOfData e.2)) := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨t, b, x⟩
    simp only [hammersleyTimedUpdatePoints, List.map_map, Function.comp_def] at ih
    cases b <;> simpa [hammersleyTimedUpdatePoints, hammersleyEventOfData,
      hammersleySinkUpdates, Function.comp_def] using ih

/-- For chronological events with distinct update locations, the longest
chain of update points equals the sink-free Hammersley particle count. -/
theorem longestChain_timedUpdatePoints_eq (events : List (ℝ × (Bool × ℝ)))
    (ht : events.Pairwise (fun p q => p.1 < q.1))
    (hnd : (hammersleySinkUpdates (events.map (fun e => hammersleyEventOfData e.2))).Nodup) :
    longestChain {z | z ∈ hammersleyTimedUpdatePoints events} =
      ((hammersleyEvolve ∅ (hammersleySinkUpdates
        (events.map (fun e => hammersleyEventOfData e.2)))).card : ℕ∞) := by
  have h := longestChain_eq_hammersleyEvolve_card (hammersleyTimedUpdatePoints events)
    (pairwise_hammersleyTimedUpdatePoints events ht)
    (by rwa [hammersleyTimedUpdatePoints_locations])
  rwa [hammersleyTimedUpdatePoints_locations] at h

/-- A chronological update chain is bounded by the sink-driven particle
count plus the number of sink events. -/
theorem longestChain_timedUpdatePoints_le_sink (A : Finset ℝ)
    (events : List (ℝ × (Bool × ℝ)))
    (ht : events.Pairwise (fun p q => p.1 < q.1))
    (hnd : (hammersleySinkUpdates (events.map (fun e => hammersleyEventOfData e.2))).Nodup)
    (hfresh : ∀ x ∈ hammersleySinkUpdates (events.map (fun e => hammersleyEventOfData e.2)), x ∉ A) :
    (longestChain {z | z ∈ hammersleyTimedUpdatePoints events}).toNat ≤
      (hammersleySinkEvolve A (events.map (fun e => hammersleyEventOfData e.2))).card +
        hammersleySinkCount (events.map (fun e => hammersleyEventOfData e.2)) := by
  rw [longestChain_timedUpdatePoints_eq events ht hnd, ENat.toNat_coe]
  exact hammersleyEvolve_empty_card_le_sink_add_count A _ hnd hfresh

end ParetoPeeling
