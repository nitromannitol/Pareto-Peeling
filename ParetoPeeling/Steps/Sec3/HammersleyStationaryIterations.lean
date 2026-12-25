import ParetoPeeling.Steps.Sec3.HammersleyPoissonStationary

/-! # Stationarity through multiple Hammersley events

The uniform Poisson law remains invariant through every fixed number of
independent update-or-sink events, and its mean counts stay constant.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

/-- Every fixed number of events preserves the uniform Poisson law. -/
theorem poisson_uniform_eventKernel_pow_invariant (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate) (n : ℕ) :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    ((hammersleyEventKernel p ν) ^ n).Invariant μ := by
  dsimp only
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  apply kernel_invariant_pow
  exact poisson_uniform_eventKernel_invariant L rate hL hrate

/-- The expected subinterval count is unchanged after any fixed number of events. -/
theorem poisson_uniform_eventKernel_pow_mean (L rate t : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (ht0 : 0 ≤ t) (htL : t ≤ L) (n : ℕ) :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    (∫ A : FinitePointConfiguration ℝ, (A.count (Ioc 0 t) : ℝ)
      ∂(μ.bind ((hammersleyEventKernel p ν) ^ n))) = rate * t := by
  dsimp only
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  let p := hammersleyUpdateProbability L rate hL hrate
  change (∫ A : FinitePointConfiguration ℝ, (A.count (Ioc 0 t) : ℝ)
      ∂(μ.bind ((hammersleyEventKernel p ν) ^ n))) = rate * t
  have h := (poisson_uniform_eventKernel_pow_invariant L rate hL hrate n)
  rw [h.def]
  exact poisson_uniformConfiguration_integral_count L rate t hL hrate.le ht0 htL


/-- Averaging over any independent event count preserves the mean count. -/
theorem poisson_uniform_eventKernel_randomSteps_mean (L rate t : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (ht0 : 0 ≤ t) (htL : t ≤ L) (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    (∫ n, ∫ A : FinitePointConfiguration ℝ, (A.count (Ioc 0 t) : ℝ)
      ∂(μ.bind ((hammersleyEventKernel p ν) ^ n)) ∂ρ) = rate * t := by
  dsimp only
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  simp_rw [poisson_uniform_eventKernel_pow_mean L rate t hL hrate ht0 htL]
  simp


/-- An independent random number of events preserves the full Poisson law. -/
theorem poisson_uniform_eventKernel_randomSteps_invariant (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    ρ.bind (fun n => μ.bind ((hammersleyEventKernel p ν) ^ n)) = μ := by
  dsimp only
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  let p := hammersleyUpdateProbability L rate hL hrate
  change ρ.bind (fun n => μ.bind ((hammersleyEventKernel p ν) ^ n)) = μ
  have heq : (fun n : ℕ => μ.bind ((hammersleyEventKernel p ν) ^ n)) = fun _ => μ := by
    funext n
    exact (poisson_uniform_eventKernel_pow_invariant L rate hL hrate n).def
  rw [heq, Measure.bind_const, measure_univ, one_smul]

end ParetoPeeling
