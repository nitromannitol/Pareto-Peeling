import ParetoPeeling.Steps.Sec3.HammersleySamplesRegular

/-! # Sampled chains and chronological particles

The longest chain of the marked update cloud equals the number of particles
in the sink-free chronological update evolution.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
namespace ParetoPeeling

/-- Distinct sampled locations give a duplicate-free chronological update list. -/
theorem nodup_hammersleyChronologicalUpdates (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) (hloc : Function.Injective (fun i => (events i).2)) :
    (hammersleySinkUpdates ((hammersleyChronologicalEvents n times events).map
      (fun e => hammersleyEventOfData e.2))).Nodup := by
  rw [← hammersleyTimedUpdatePoints_locations]
  let E := hammersleyChronologicalEvents n times events
  have hfull : (E.map (fun e => e.2.2)).Nodup := by
    dsimp only [E, hammersleyChronologicalEvents]
    rw [List.map_ofFn, List.nodup_ofFn]
    intro i j hij
    apply (Tuple.sort (fun k : Fin n => times k)).injective
    apply Fin.ext
    exact hloc hij
  have hsub : ((E.filter (fun e => e.2.1)).map (fun e => e.2.2)).Sublist
      (E.map (fun e => e.2.2)) := List.Sublist.map _ List.filter_sublist
  have h := hfull.sublist hsub
  simpa only [hammersleyTimedUpdatePoints, List.map_map, Function.comp_def, pt_one] using h

/-- Under distinctness and support assumptions, a marked update cloud's
longest chain is the sink-free chronological particle count. -/
theorem longestChain_hammersleyMarkedCloud_eq (n : ℕ) (times : ℕ → ℝ)
    (events : ℕ → Bool × ℝ) (T L : ℝ) (ht : Function.Injective times)
    (hloc : Function.Injective (fun i => (events i).2))
    (htime : ∀ i < n, times i ∈ Ioc 0 T)
    (hsupport : ∀ i < n, (events i).1 = true → (events i).2 ∈ Ioc 0 L) :
    longestChain (PoissonConstruction.points (n, fun i => hammersleyMarkedPoint (times i, events i)) ∩
      planarCoordinateSet (Ioc 0 T) (Ioc 0 L)) =
    ((hammersleyEvolve ∅ (hammersleySinkUpdates ((hammersleyChronologicalEvents n times events).map
      (fun e => hammersleyEventOfData e.2)))).card : ℕ∞) := by
  rw [← hammersleyChronologicalEvents_updatePoints n times events T L ht htime hsupport]
  exact longestChain_timedUpdatePoints_eq _ (pairwise_hammersleyChronologicalEvents n times events ht)
    (nodup_hammersleyChronologicalUpdates n times events hloc)

/-- The chain-particle identity holds almost surely for independent uniform
samples with any Poisson event count. -/
theorem ae_longestChain_hammersleyMarkedCloud_eq (T L : ℝ) (hT : 0 < T) (hL : 0 < L)
    (p : unitInterval) (r : ℝ≥0) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    ∀ᵐ q ∂((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
      (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))),
      longestChain (PoissonConstruction.points
        (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) ∩
          planarCoordinateSet (Ioc 0 T) (Ioc 0 L)) =
      ((hammersleyEvolve ∅ (hammersleySinkUpdates
        ((hammersleyChronologicalEvents q.1 q.2.1 q.2.2).map
          (fun e => hammersleyEventOfData e.2)))).card : ℕ∞) := by
  dsimp only
  filter_upwards [ae_hammersleySamples_regular T L hT hL p r] with q hq
  exact longestChain_hammersleyMarkedCloud_eq q.1 q.2.1 q.2.2 T L hq.1 hq.2.1
    (fun i _ => hq.2.2.1 i) (fun i _ _ => hq.2.2.2 i)

end ParetoPeeling
