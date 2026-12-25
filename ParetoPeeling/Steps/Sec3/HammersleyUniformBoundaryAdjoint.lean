import ParetoPeeling.Steps.Sec3.HammersleyUniformConfiguration
import ParetoPeeling.Steps.Sec3.HammersleyBirthAdjoint
import ParetoPeeling.Steps.Sec3.HammersleyGapIntegrals

/-! # Boundary adjoints for uniform Poisson configurations

For the constant-intensity Poisson law, the sink and rightmost-birth terms
have integral forms in terms of the corresponding boundary gaps.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

open Classical in
/-- The nonempty sink term is the integral over new leftmost positions. -/
theorem poisson_uniform_sink_adjoint (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (1 / rate) * (∫ A : FinitePointConfiguration ℝ,
      if A.points.Nonempty then f A.sink else 0 ∂(poissonConfigurationLaw r ν)) =
    ∫ A : FinitePointConfiguration ℝ, (∫ x in Ioc 0 L,
      if ∀ y ∈ A.points, x < y then f A else 0) ∂(poissonConfigurationLaw r ν) := by
  classical
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  haveI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  have h := poissonConfigurationLaw_sink_adjoint r ν (realIntervalLaw_singleton L) f C hf hbound
  change (1 / rate) * (∫ A : FinitePointConfiguration ℝ,
      if A.points.Nonempty then f A.sink else 0 ∂μ) =
    ∫ A : FinitePointConfiguration ℝ, (∫ x in Ioc 0 L,
      if ∀ y ∈ A.points, x < y then f A else 0) ∂μ
  rw [h]
  calc
    _ = ∫ A : FinitePointConfiguration ℝ, (1 / rate) * ((rate * L) *
        ∫ x, if ∀ y ∈ A.points, x < y then f A else 0 ∂ν) ∂μ := by
      rw [integral_const_mul, integral_const_mul]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with A
      rw [integral_realIntervalLaw_scale L rate hL]
      field_simp


open Classical in
/-- Rightmost births are dual to the nonempty configuration term. -/
theorem poisson_uniform_birth_adjoint (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (∫ A : FinitePointConfiguration ℝ, (∫ x in Ioc 0 L,
      if ∀ y ∈ A.points, y ≤ x then f (FinitePointConfiguration.insertPoint (A, x)) else 0)
      ∂(poissonConfigurationLaw r ν)) =
    (1 / rate) * ∫ A : FinitePointConfiguration ℝ,
      if A.points.Nonempty then f A else 0 ∂(poissonConfigurationLaw r ν) := by
  classical
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  haveI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  have h := poissonConfigurationLaw_rightmost_adjoint r ν (realIntervalLaw_singleton L) f C hf hbound
  change (∫ A : FinitePointConfiguration ℝ, (∫ x in Ioc 0 L,
      if ∀ y ∈ A.points, y ≤ x then f (FinitePointConfiguration.insertPoint (A, x)) else 0) ∂μ) =
    (1 / rate) * ∫ A : FinitePointConfiguration ℝ, if A.points.Nonempty then f A else 0 ∂μ
  rw [h]
  calc
    _ = ∫ A : FinitePointConfiguration ℝ, (1 / rate) * ((rate * L) *
        ∫ x, if ∀ y ∈ A.points, y ≤ x then f (FinitePointConfiguration.insertPoint (A, x)) else 0 ∂ν) ∂μ := by
      apply integral_congr_ae
      filter_upwards with A
      rw [integral_realIntervalLaw_scale L rate hL]
      field_simp
    _ = _ := by
      rw [integral_const_mul, integral_const_mul]
      rfl


open Classical in
/-- The nonempty sink term equals the weighted left boundary gap. -/
theorem poisson_uniform_sink_eq_leftGap (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (1 / rate) * (∫ A : FinitePointConfiguration ℝ,
      if A.points.Nonempty then f A.sink else 0 ∂(poissonConfigurationLaw r ν)) =
    ∫ A : FinitePointConfiguration ℝ,
      f A * (if h : A.points.Nonempty then A.points.min' h else L)
      ∂(poissonConfigurationLaw r ν) := by
  classical
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  haveI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  have hs := poisson_uniform_sink_adjoint L rate hL hrate f C hf hbound
  change (1 / rate) * (∫ A : FinitePointConfiguration ℝ,
      if A.points.Nonempty then f A.sink else 0 ∂μ) =
    ∫ A : FinitePointConfiguration ℝ,
      f A * (if h : A.points.Nonempty then A.points.min' h else L) ∂μ
  rw [hs]
  apply integral_congr_ae
  filter_upwards [poissonConfigurationLaw_ae_mem_interval L ν (realIntervalLaw_ae_mem L) r] with A hA
  have hfun : (fun x : ℝ => if ∀ y ∈ A.points, x < y then f A else 0) =
      fun x => f A * (if ∀ y ∈ A.points, x < y then (1 : ℝ) else 0) := by
    funext x
    split_ifs <;> simp
  rw [hfun, integral_const_mul, integral_hammersleyLeftGap A.points L hL.le hA]

end ParetoPeeling
