import ParetoPeeling.Steps.Sec3.HammersleySampledComparison
import ParetoPeeling.Steps.Sec3.HammersleyPoissonCount

/-! # Integrability of sampled update chains

The update cloud has finite intensity on a bounded rectangle, so its chain
length is almost everywhere measurable and has finite mean.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The longest chain of the sampled unit-intensity update cloud is integrable. -/
theorem integrable_hammersleyUniform_sampledChain (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    Integrable (fun q : ℕ × ((ℕ → ℝ) × (ℕ → Bool × ℝ)) =>
      ((longestChain (PoissonConstruction.points
        (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) ∩
          planarCoordinateSet (Ioc 0 T) (Ioc 0 L))).toNat : ℝ))
      ((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
        (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))) := by
  dsimp only
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let S := planarCoordinateSet (Ioc 0 T) (Ioc 0 L)
  let D := rect 0 (pt T L)
  let P := (poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
    (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))
  let Z : (ℕ × ((ℕ → ℝ) × (ℕ → Bool × ℝ))) → Set Plane := fun q =>
    PoissonConstruction.points (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) ∩ S
  have hS : S ⊆ D := by
    intro z hz
    change z 0 ∈ Ioc 0 T ∧ z 1 ∈ Ioc 0 L at hz
    change 0 ≤ z 0 ∧ z 0 ≤ T ∧ 0 ≤ z 1 ∧ z 1 ≤ L
    exact ⟨hz.1.1.le, hz.1.2, hz.2.1.le, hz.2.2⟩
  have hZ (q) : Z q ∩ D = Z q := inter_eq_left.mpr (fun z hz => hS hz.2)
  have hX : HigherDim.IsPoissonPointProcess P Z
      (((volume : Measure Plane).restrict S).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))) := by
    simpa only [withDensity_const, ENNReal.ofReal_one, one_smul] using
      (poisson_hammersleyUniform_updateCloud T L rate hT hL hrate).toHigherDim
  have hh := HigherDim.poisson_real_intensity_chainHeight_integrable S 1 hX D
    (isClosed_rect _ _).measurableSet (isCompact_rect _ _).isBounded CompLE isClosed_compLE.measurableSet
  change Integrable (fun q => ((longestChain (Z q)).toNat : ℝ)) P
  simpa only [hZ, ← longestChain_eq_chainHeight] using hh.2

end ParetoPeeling
