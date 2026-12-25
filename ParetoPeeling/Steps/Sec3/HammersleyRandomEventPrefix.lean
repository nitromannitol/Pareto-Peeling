import ParetoPeeling.Steps.Sec3.HammersleyEventPrefixLaw

/-! # Random Hammersley event prefixes

A Poisson configuration remains stationary through an independent random
number of independently sampled Hammersley events.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal
namespace ParetoPeeling

/-- A random independent number of iid events preserves a Poisson configuration. -/
theorem poisson_uniform_hammersleyEventPrefix_random_law (L rate : ℝ) (hL : 0 < L)
    (hrate : 0 < rate) (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    (ρ.prod (μ.prod (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))).map
      (fun q => hammersleyEventPrefix q.2.1 q.2.2 q.1) = μ := by
  dsimp only
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  letI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  let p := hammersleyUpdateProbability L rate hL hrate
  let Q := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
  change (ρ.prod (μ.prod Q)).map (fun q => hammersleyEventPrefix q.2.1 q.2.2 q.1) = μ
  ext s hs
  rw [Measure.map_apply measurable_hammersleyEventPrefix_random hs,
    Measure.prod_apply (measurable_hammersleyEventPrefix_random hs)]
  have h (n : ℕ) : (μ.prod Q) (Prod.mk n ⁻¹'
      (fun q : ℕ × (FinitePointConfiguration ℝ × (ℕ → Bool × ℝ)) =>
        hammersleyEventPrefix q.2.1 q.2.2 q.1) ⁻¹' s) = μ s := by
    change (μ.prod Q) ((fun q => hammersleyEventPrefix q.1 q.2 n) ⁻¹' s) = μ s
    rw [← Measure.map_apply (measurable_hammersleyEventPrefix n) hs,
      poisson_uniform_hammersleyEventPrefix_law L rate hL hrate n]
  simp_rw [h]
  simp

end ParetoPeeling
