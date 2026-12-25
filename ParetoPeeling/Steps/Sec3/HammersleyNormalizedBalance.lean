import ParetoPeeling.Steps.Sec3.HammersleyGeneratorBalance

/-! # Normalized event balance

Normalizing the Hammersley update and sink rates gives a one-event
expectation identity for the uniform Poisson configuration law.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

/-- The normalized update and sink mixture preserves bounded observables in expectation. -/
theorem poisson_uniform_normalized_event_balance (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (rate * L / (rate * L + 1)) *
      (∫ x, ∫ A : FinitePointConfiguration ℝ,
        f (FinitePointConfiguration.update (A, x)) ∂(poissonConfigurationLaw r ν) ∂ν) +
    (1 / (rate * L + 1)) * (∫ A : FinitePointConfiguration ℝ,
      f A.sink ∂(poissonConfigurationLaw r ν)) =
      ∫ A, f A ∂(poissonConfigurationLaw r ν) := by
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  have h := poisson_uniform_hammersley_generator_balance L rate hL hrate f C hf hbound
  have hscale := integral_realIntervalLaw_scale L 1 hL (fun x =>
    ∫ A : FinitePointConfiguration ℝ, f (FinitePointConfiguration.update (A, x)) ∂μ)
  simp only [one_mul] at hscale
  change (∫ x in Ioc 0 L, ∫ A : FinitePointConfiguration ℝ,
      f (FinitePointConfiguration.update (A, x)) ∂μ) +
    (1 / rate) * (∫ A : FinitePointConfiguration ℝ, f A.sink ∂μ) =
    (L + 1 / rate) * ∫ A, f A ∂μ at h
  rw [← hscale] at h
  change (rate * L / (rate * L + 1)) *
      (∫ x, ∫ A : FinitePointConfiguration ℝ,
        f (FinitePointConfiguration.update (A, x)) ∂μ ∂ν) +
    (1 / (rate * L + 1)) * (∫ A : FinitePointConfiguration ℝ, f A.sink ∂μ) =
      ∫ A, f A ∂μ
  set U := ∫ x, ∫ A : FinitePointConfiguration ℝ, f (FinitePointConfiguration.update (A, x)) ∂μ ∂ν
  set S := ∫ A : FinitePointConfiguration ℝ, f A.sink ∂μ
  set V := ∫ A : FinitePointConfiguration ℝ, f A ∂μ
  clear_value U S V
  have hd : rate * L + 1 ≠ 0 := by positivity
  have hr : rate ≠ 0 := hrate.ne'
  field_simp at h ⊢
  nlinarith [h]

end ParetoPeeling
