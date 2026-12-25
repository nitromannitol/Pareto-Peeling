import ParetoPeeling.Steps.Sec3.HammersleySinkSampleCount

/-! # Sink counts under chronological sorting

Sorting event times does not change the number of sink flags.
-/

namespace ParetoPeeling

/-- Sink-event count is the number of false flags in an event-data list. -/
theorem hammersleySinkCount_map_data (events : List (Bool × ℝ)) :
    hammersleySinkCount (events.map hammersleyEventOfData) =
      (events.filter (fun e => !e.1)).length := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨b, x⟩
    cases b <;> simp [hammersleyEventOfData, hammersleySinkCount, ih, Nat.add_comm]

/-- Counting sink flags in a sampled prefix agrees with filtering its list. -/
theorem hammersleySampleSinkCount_eq_filter (n : ℕ) (events : ℕ → Bool × ℝ) :
    hammersleySampleSinkCount n events =
      (((List.range n).map events).filter (fun e => !e.1)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hammersleySampleSinkCount, Finset.sum_range_succ, List.range_succ,
      List.map_append, List.map_singleton, List.filter_append, List.length_append] at ih ⊢
    rw [ih]
    cases h : (events n).1 <;> simp [h, Nat.add_comm]

/-- Sorting by time leaves the sink-event count unchanged. -/
theorem hammersleyChronologicalEvents_sinkCount (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) :
    hammersleySinkCount ((hammersleyChronologicalEvents n times events).map
      (fun e => hammersleyEventOfData e.2)) = hammersleySampleSinkCount n events := by
  have hp : ((hammersleyChronologicalEvents n times events).map Prod.snd).Perm
      ((List.range n).map events) := by
    rw [hammersleyChronologicalEvents, List.map_ofFn]
    have h : (List.range n).map events = List.ofFn (fun i : Fin n => events i) := by
      simpa only [List.length_range, List.getElem_range, Fin.val_cast] using
        (List.ofFn_getElem_eq_map (List.range n) events).symm
    rw [h]
    exact (Tuple.sort (fun i : Fin n => times i)).ofFn_comp_perm (fun i => events i)
  have hc := (hp.filter (fun e => !e.1)).length_eq
  calc
    _ = hammersleySinkCount (((hammersleyChronologicalEvents n times events).map Prod.snd).map
        hammersleyEventOfData) := by rw [List.map_map]; rfl
    _ = _ := by
      rw [hammersleySinkCount_map_data, hammersleySampleSinkCount_eq_filter]
      exact hc

end ParetoPeeling
