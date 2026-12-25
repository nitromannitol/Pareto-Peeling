import ParetoPeeling.Steps.Sec3.HammersleyTimedEvents
import ParetoPeeling.Steps.Sec3.ChronologicalSampleOrder
import ParetoPeeling.Steps.Sec3.HammersleyEventPrefix
import Mathlib.Data.List.FinRange

/-! # Chronologically ordered sampled events

A finite sample of event times and data can be listed in chronological order
without changing the set of sampled events.
-/

namespace ParetoPeeling

/-- The first `n` timed event samples, listed in chronological order. -/
noncomputable def hammersleyChronologicalEvents (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) : List (ℝ × (Bool × ℝ)) :=
  List.ofFn fun i : Fin n =>
    let j := Tuple.sort (fun k : Fin n => times k) i
    (times j, events j)

/-- With distinct sample times, the chronological event list is strictly
ordered by time. -/
theorem pairwise_hammersleyChronologicalEvents (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) (ht : Function.Injective times) :
    (hammersleyChronologicalEvents n times events).Pairwise (fun p q => p.1 < q.1) := by
  rw [hammersleyChronologicalEvents, List.pairwise_ofFn]
  intro i j hij
  let σ := Tuple.sort (fun k : Fin n => times k)
  have hle : times (σ i) ≤ times (σ j) := Tuple.monotone_sort (fun k : Fin n => times k) hij.le
  apply lt_of_le_of_ne hle
  intro heq
  have : σ i = σ j := Fin.ext (ht heq)
  exact hij.ne (σ.injective this)

/-- Chronological sorting preserves membership in the finite collection of
timed event samples. -/
theorem mem_hammersleyChronologicalEvents (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) (q : ℝ × (Bool × ℝ)) :
    q ∈ hammersleyChronologicalEvents n times events ↔
      ∃ i : Fin n, (times i, events i) = q := by
  simp only [hammersleyChronologicalEvents, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Tuple.sort (fun k : Fin n => times k) i, hi⟩
  · rintro ⟨i, hi⟩
    let σ := Tuple.sort (fun k : Fin n => times k)
    refine ⟨σ.symm i, ?_⟩
    change (times (σ (σ.symm i)), events (σ (σ.symm i))) = q
    rw [Equiv.apply_symm_apply]
    exact hi

/-- The event-data sequence in the chronological list is the sorted prefix
used by the measurable event evolution. -/
theorem hammersleyChronologicalEvents_data (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) :
    (hammersleyChronologicalEvents n times events).map Prod.snd =
      (List.range n).map (fun i => events (chronologicalSampleOrder n times i)) := by
  rw [hammersleyChronologicalEvents, List.map_ofFn]
  have h : (List.range n).map (fun i => events (chronologicalSampleOrder n times i)) =
      List.ofFn (fun i : Fin n => events (chronologicalSampleOrder n times i)) := by
    simpa only [List.length_range, List.getElem_range, Fin.val_cast] using
      (List.ofFn_getElem_eq_map (List.range n)
        (fun i => events (chronologicalSampleOrder n times i))).symm
  rw [h]
  congr 1
  funext i
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  change events ((Tuple.sort (fun k : Fin n => times k)) i) =
    events ((Tuple.sort (fun k : Fin n => times k)).viaFintypeEmbedding e (e i))
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
  rfl

/-- The sorted event prefix is the sink evolution of the chronological
sampled event list. -/
theorem hammersleyEventPrefix_chronological_points (A : FinitePointConfiguration ℝ)
    (n : ℕ) (times : ℕ → ℝ) (events : ℕ → Bool × ℝ) :
    (hammersleyEventPrefix A (fun i => events (chronologicalSampleOrder n times i)) n).points =
      hammersleySinkEvolve A.points ((hammersleyChronologicalEvents n times events).map
        (fun e => hammersleyEventOfData e.2)) := by
  rw [hammersleyEventPrefix_points, ← hammersleyChronologicalEvents_data, List.map_map]
  rfl

end ParetoPeeling
