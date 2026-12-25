import ParetoPeeling.Steps.Sec3.HammersleyUniformMoveAdjoint

/-! # Generator balance for uniform Poisson configurations

The expected Hammersley update and sink contributions balance for every
bounded measurable observable under a constant-intensity Poisson law.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ParetoPeeling

open Classical in
/-- A uniform Poisson configuration has zero expected generator. -/
theorem poisson_uniform_hammersley_generator_balance (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (∫ x in Ioc 0 L, ∫ A : FinitePointConfiguration ℝ,
      f (FinitePointConfiguration.update (A, x)) ∂(poissonConfigurationLaw r ν)) +
    (1 / rate) * (∫ A : FinitePointConfiguration ℝ, f A.sink ∂(poissonConfigurationLaw r ν)) =
    (L + 1 / rate) * ∫ A, f A ∂(poissonConfigurationLaw r ν) := by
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
  have hC : 0 ≤ C := (norm_nonneg (f ⟨∅⟩)).trans (hbound ⟨∅⟩)
  let moved : FinitePointConfiguration ℝ × ℝ → ℝ := fun p =>
    if ∃ z ∈ p.1.points, p.2 < z then f (FinitePointConfiguration.update p) else 0
  let born : FinitePointConfiguration ℝ × ℝ → ℝ := fun p =>
    if ∃ z ∈ p.1.points, p.2 < z then 0 else f (FinitePointConfiguration.update p)
  have hm : Measurable moved := Measurable.ite FinitePointConfiguration.measurableSet_exists_right
    (hf.comp FinitePointConfiguration.measurable_update) measurable_const
  have hb : Measurable born := Measurable.ite FinitePointConfiguration.measurableSet_exists_right
    measurable_const (hf.comp FinitePointConfiguration.measurable_update)
  have hmi : Integrable moved (μ.prod σ) := (integrable_const C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      dsimp [moved]
      split_ifs
      · exact hbound _
      · simpa using hC)
  have hbi : Integrable born (μ.prod σ) := (integrable_const C).mono' hb.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      dsimp [born]
      split_ifs
      · simpa using hC
      · exact hbound _)
  have hsplit (p : FinitePointConfiguration ℝ × ℝ) :
      moved p + born p = f (FinitePointConfiguration.update p) := by
    dsimp [moved, born]
    split_ifs <;> simp
  have hu : Integrable (fun p : FinitePointConfiguration ℝ × ℝ =>
      f (FinitePointConfiguration.update p)) (μ.prod σ) := by
    exact (hmi.add hbi).congr (Filter.Eventually.of_forall hsplit)
  have hUpdate : (∫ x, (∫ A, f (FinitePointConfiguration.update (A, x)) ∂μ) ∂σ) =
      (∫ x, (∫ A, moved (A, x) ∂μ) ∂σ) +
        ∫ x, (∫ A, born (A, x) ∂μ) ∂σ := by
    rw [← integral_prod_symm _ hu, ← integral_prod_symm _ hmi,
      ← integral_prod_symm _ hbi, ← integral_add hmi hbi]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => (hsplit p).symm
  have hBorn : (∫ x, (∫ A, born (A, x) ∂μ) ∂σ) =
      (1 / rate) * ∫ A : FinitePointConfiguration ℝ,
        if A.points.Nonempty then f A else 0 ∂μ := by
    rw [← integral_prod_symm _ hbi, integral_prod _ hbi]
    have heq : ∀ A : FinitePointConfiguration ℝ, (∫ x, born (A, x) ∂σ) =
        ∫ x, (if ∀ y ∈ A.points, y ≤ x then f (FinitePointConfiguration.insertPoint (A, x)) else 0) ∂σ := by
      intro A
      apply integral_congr_ae
      filter_upwards with x
      by_cases he : ∃ z ∈ A.points, x < z
      · have hn : ¬ ∀ y ∈ A.points, y ≤ x := by
          rintro hall
          obtain ⟨z, hz, hxz⟩ := he
          exact (not_le_of_gt hxz) (hall z hz)
        simp [born, he, hn]
      · have hall : ∀ y ∈ A.points, y ≤ x := by
          intro y hy
          exact le_of_not_gt (fun hxy => he ⟨y, hy, hxy⟩)
        have hupdate := FinitePointConfiguration.update_eq (A, x)
        rw [if_neg he] at hupdate
        simp only [born, if_neg he, if_pos hall, hupdate]
    simp_rw [heq]
    exact poisson_uniform_birth_adjoint L rate hL hrate f C hf hbound
  let leftGap : FinitePointConfiguration ℝ → ℝ := fun A =>
    if A.points.Nonempty then A.first else L
  have hleftmeas : Measurable leftGap := Measurable.ite FinitePointConfiguration.measurableSet_nonempty
    FinitePointConfiguration.measurable_first measurable_const
  have hgaprange : ∀ᵐ A ∂μ, 0 ≤ leftGap A ∧ leftGap A ≤ L := by
    filter_upwards [poissonConfigurationLaw_ae_mem_interval L ν (realIntervalLaw_ae_mem L) r] with A hA
    by_cases he : A.points.Nonempty
    · have hx : A.first ∈ A.points := by simp [FinitePointConfiguration.first, he, Finset.min'_mem]
      have := hA A.first hx
      simpa [leftGap, he] using ⟨this.1.le, this.2⟩
    · simp [leftGap, he, hL.le]
  have hleftint : Integrable (fun A => f A * leftGap A) μ := by
    apply (integrable_const (C * L)).mono' (hf.mul hleftmeas).aestronglyMeasurable
    filter_upwards [hgaprange] with A hA
    change ‖f A * leftGap A‖ ≤ C * L
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hA.1]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hbound A) hA.2 hA.1 hC
  have hrightint : Integrable (fun A => f A * (L - leftGap A)) μ := by
    apply (integrable_const (C * L)).mono' (hf.mul (measurable_const.sub hleftmeas)).aestronglyMeasurable
    filter_upwards [hgaprange] with A hA
    change ‖f A * (L - leftGap A)‖ ≤ C * L
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hA.2)]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hbound A) (by linarith) (sub_nonneg.mpr hA.2) hC
  have hfint : Integrable f μ := (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  let fnonempty : FinitePointConfiguration ℝ → ℝ := fun A => if A.points.Nonempty then f A else 0
  let fempty : FinitePointConfiguration ℝ → ℝ := fun A => if A.points.Nonempty then 0 else f A
  have hni : Integrable fnonempty μ := (integrable_const C).mono'
    (Measurable.ite FinitePointConfiguration.measurableSet_nonempty hf measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun A => by
      dsimp [fnonempty]
      split_ifs
      · exact hbound _
      · simpa using hC)
  have hei : Integrable fempty μ := (integrable_const C).mono'
    (Measurable.ite FinitePointConfiguration.measurableSet_nonempty measurable_const hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun A => by
      dsimp [fempty]
      split_ifs
      · simpa using hC
      · exact hbound _)
  have hSinkSplit : (∫ A, f A.sink ∂μ) =
      (∫ A, if A.points.Nonempty then f A.sink else 0 ∂μ) + ∫ A, fempty A ∂μ := by
    have hnSink : Integrable (fun A : FinitePointConfiguration ℝ =>
        if A.points.Nonempty then f A.sink else 0) μ := (integrable_const C).mono'
      (Measurable.ite FinitePointConfiguration.measurableSet_nonempty
        (hf.comp FinitePointConfiguration.measurable_sink) measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun A => by
        split_ifs
        · exact hbound _
        · simpa using hC)
    rw [← integral_add hnSink hei]
    apply integral_congr_ae
    filter_upwards with A
    by_cases hA : A.points.Nonempty
    · simp [fempty, hA]
    · have ha : A.points = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      have hs : A.sink = A := by cases A with | mk s => simp only at ha; subst s; rfl
      simp [fempty, hA, hs]
  have hfn : (∫ A, fnonempty A ∂μ) + (∫ A, fempty A ∂μ) = ∫ A, f A ∂μ := by
    rw [← integral_add hni hei]
    apply integral_congr_ae
    filter_upwards with A
    by_cases hA : A.points.Nonempty <;> simp [fnonempty, fempty, hA]
  have hgap : (∫ A, f A * (L - leftGap A) ∂μ) + (∫ A, f A * leftGap A ∂μ) =
      L * ∫ A, f A ∂μ := by
    rw [← integral_add hrightint hleftint, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with A
    ring
  change (∫ x, (∫ A, f (FinitePointConfiguration.update (A, x)) ∂μ) ∂σ) +
    (1 / rate) * (∫ A, f A.sink ∂μ) = (L + 1 / rate) * ∫ A, f A ∂μ
  rw [hUpdate, hBorn, hSinkSplit]
  have hleft (A : FinitePointConfiguration ℝ) : leftGap A =
      (if h : A.points.Nonempty then A.points.min' h else L) := by
    by_cases hA : A.points.Nonempty <;> simp [leftGap, FinitePointConfiguration.first, hA]
  have hMove := poisson_uniform_move_eq_rightGaps L rate hL hrate f C hf hbound
  have hSink := poisson_uniform_sink_eq_leftGap L rate hL hrate f C hf hbound
  simp_rw [← hleft] at hMove hSink
  change (∫ x, (∫ A, moved (A, x) ∂μ) ∂σ) =
    ∫ A, f A * (L - leftGap A) ∂μ at hMove
  change (1 / rate) * (∫ A : FinitePointConfiguration ℝ,
    if A.points.Nonempty then f A.sink else 0 ∂μ) = ∫ A, f A * leftGap A ∂μ at hSink
  rw [hMove]
  rw [mul_add, hSink]
  rw [← hfn]
  nlinarith [hgap]

end ParetoPeeling
