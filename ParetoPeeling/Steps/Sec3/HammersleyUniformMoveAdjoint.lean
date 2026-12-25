import ParetoPeeling.Steps.Sec3.HammersleyGapInsertion

/-! # Poisson adjoint of interior Hammersley moves

Under a uniform Poisson law, the expected contribution from updates that
move an existing particle equals the expected weighted sum of right gaps.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ParetoPeeling

open Classical in
/-- Integrating moved-particle updates gives the weighted right-gap sum. -/
theorem poisson_uniform_move_eq_rightGaps (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (∫ x in Ioc 0 L, ∫ A : FinitePointConfiguration ℝ,
      if ∃ z ∈ A.points, x < z then f (FinitePointConfiguration.update (A, x)) else 0
      ∂(poissonConfigurationLaw r ν)) =
    ∫ A : FinitePointConfiguration ℝ,
      f A * (L - (if h : A.points.Nonempty then A.points.min' h else L))
      ∂(poissonConfigurationLaw r ν) := by
  classical
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  let σ := (volume : Measure ℝ).restrict (Ioc 0 L)
  haveI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  haveI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  haveI : IsFiniteMeasure σ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let H : FinitePointConfiguration ℝ × ℝ → ℝ := fun p =>
    ∫ y, (if p.2 < y ∧ ∀ z ∈ p.1.points, p.2 < z → y ≤ z then
      f (FinitePointConfiguration.insertPoint p) else 0) ∂σ
  have hHmeas : Measurable H := by
    have hm : Measurable (fun q : (FinitePointConfiguration ℝ × ℝ) × ℝ =>
        if q.1.2 < q.2 ∧ ∀ z ∈ q.1.1.points, q.1.2 < z → q.2 ≤ z then
          f (FinitePointConfiguration.insertPoint q.1) else 0) :=
      Measurable.ite FinitePointConfiguration.measurableSet_gap
        (hf.comp (FinitePointConfiguration.measurable_insertPoint.comp measurable_fst)) measurable_const
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := σ)).measurable
  have hC : 0 ≤ C := (norm_nonneg (f ⟨∅⟩)).trans (hbound ⟨∅⟩)
  have hHbound (p : FinitePointConfiguration ℝ × ℝ) : ‖H p‖ ≤ C * L := by
    have hfin : (volume : Measure ℝ) (Ioc 0 L) < ∞ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have h := norm_setIntegral_le_of_norm_le_const_ae (C := C) hfin
      (f := fun y : ℝ => if p.2 < y ∧ ∀ z ∈ p.1.points, p.2 < z → y ≤ z then
        f (FinitePointConfiguration.insertPoint p) else 0)
      (Filter.Eventually.of_forall fun y => by
        split_ifs
        · exact hbound _
        · simpa using hC)
    simpa [H, σ, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hL.le] using h
  have hHI : Integrable H (μ.prod σ) :=
    (integrable_const (C * L)).mono' hHmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hHbound)
  have hpoint (x : ℝ) :
      (∫ A : FinitePointConfiguration ℝ, if ∃ z ∈ A.points, x < z then
        f (FinitePointConfiguration.update (A, x)) else 0 ∂μ) =
      rate * ∫ A, H (A, x) ∂μ := by
    have h := poissonConfigurationLaw_update_move_insertion r ν (realIntervalLaw_singleton L)
      f C x hf hbound
    calc
      _ = (rate * L) * ∫ A : FinitePointConfiguration ℝ, ∫ y,
          if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then
            f (FinitePointConfiguration.insertPoint (A, x)) else 0 ∂ν ∂μ := h
      _ = ∫ A : FinitePointConfiguration ℝ, (rate * L) * (∫ y,
          if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then
            f (FinitePointConfiguration.insertPoint (A, x)) else 0 ∂ν) ∂μ := by
        rw [integral_const_mul]
      _ = ∫ A : FinitePointConfiguration ℝ, rate * H (A, x) ∂μ := by
        apply integral_congr_ae
        filter_upwards with A
        exact integral_realIntervalLaw_scale L rate hL _
      _ = _ := integral_const_mul _ _
  have hswap : (∫ x, (∫ A, H (A, x) ∂μ) ∂σ) = ∫ A, (∫ x, H (A, x) ∂σ) ∂μ := by
    rw [← integral_prod_symm _ hHI, integral_prod _ hHI]
  have hgap := poisson_uniform_weightedRightGaps L rate hL hrate f C hf hbound
  change (∫ x, (∫ A : FinitePointConfiguration ℝ,
      if ∃ z ∈ A.points, x < z then f (FinitePointConfiguration.update (A, x)) else 0 ∂μ) ∂σ) =
    ∫ A : FinitePointConfiguration ℝ,
      f A * (L - (if h : A.points.Nonempty then A.points.min' h else L)) ∂μ
  rw [hgap]
  calc
    _ = ∫ x, (rate * ∫ A, H (A, x) ∂μ) ∂σ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = rate * ∫ x, (∫ A, H (A, x) ∂μ) ∂σ := integral_const_mul _ _
    _ = rate * ∫ A, (∫ x, H (A, x) ∂σ) ∂μ := by rw [hswap]
    _ = _ := rfl

end ParetoPeeling
