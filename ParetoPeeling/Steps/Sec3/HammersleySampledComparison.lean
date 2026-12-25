import ParetoPeeling.Steps.Sec3.HammersleySampleProjection

/-! # Comparison of a sampled chain with sink evolution

A marked Poisson update cloud can be compared pathwise with the sink-driven
particle evolution started from an independent finite configuration.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The sampled longest chain is at most the sink-driven particle count plus
the number of sampled sinks, almost surely. -/
theorem ae_hammersleySampledChain_le_sink (T L : ℝ) (hT : 0 < T) (hL : 0 < L)
    (p : unitInterval) (r : ℝ≥0) (μ : Measure (FinitePointConfiguration ℝ)) [IsProbabilityMeasure μ] :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let Qt := Measure.infinitePi (fun _ : ℕ => τ)
    let Qe := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
    ∀ᵐ q ∂((((poissonMeasure r).prod Qt).prod μ).prod Qe),
      (longestChain (PoissonConstruction.points
        (q.1.1.1, fun i => hammersleyMarkedPoint (q.1.1.2 i, q.2 i)) ∩
          planarCoordinateSet (Ioc 0 T) (Ioc 0 L))).toNat ≤
      (hammersleyEventPrefix q.1.2
        (fun i => q.2 (chronologicalSampleOrder q.1.1.1 q.1.1.2 i)) q.1.1.1).points.card +
      hammersleySampleSinkCount q.1.1.1 q.2 := by
  dsimp only
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let Qt := Measure.infinitePi (fun _ : ℕ => τ)
  let Qe := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
  let ρ := (poissonMeasure r).prod Qt
  let P := (ρ.prod μ).prod Qe
  have hreg := (measurePreserving_prod_forget_middle (poissonMeasure r) Qt μ Qe).quasiMeasurePreserving.tendsto_ae
    (ae_hammersleySamples_regular T L hT hL p r)
  have hfresh : ∀ᵐ q ∂P, ∀ i, (q.2 i).2 ∉ q.1.2.points :=
    ae_fresh_infinitePi_locations (ρ.prod μ) (bernoulliMeasure true false p) ν (realIntervalLaw_singleton L)
  change ∀ᵐ q ∂P, _
  filter_upwards [hreg, hfresh] with q hq hf
  let E := hammersleyChronologicalEvents q.1.1.1 q.1.1.2 q.2
  have ht : E.Pairwise (fun p q => p.1 < q.1) :=
    pairwise_hammersleyChronologicalEvents _ _ _ hq.1
  have hnd : (hammersleySinkUpdates (E.map (fun e => hammersleyEventOfData e.2))).Nodup :=
    nodup_hammersleyChronologicalUpdates _ _ _ hq.2.1
  have hfr : ∀ x ∈ hammersleySinkUpdates (E.map (fun e => hammersleyEventOfData e.2)), x ∉ q.1.2.points :=
    hammersleyChronologicalUpdates_fresh q.1.2 _ _ _ hf
  have h := longestChain_timedUpdatePoints_le_sink q.1.2.points E ht hnd hfr
  rw [hammersleyChronologicalEvents_updatePoints _ _ _ T L hq.1
    (fun i _ => hq.2.2.1 i) (fun i _ _ => hq.2.2.2 i)] at h
  rw [← hammersleyEventPrefix_chronological_points, hammersleyChronologicalEvents_sinkCount] at h
  exact h

end ParetoPeeling
