import ParetoPeeling.Steps.Sec3.HammersleyNormalizedBalance

/-! # Stationarity of uniform Poisson configurations

The normalized Hammersley event kernel preserves the uniform Poisson
configuration law. The proof uses the generator balance for bounded
measurable observables.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory
namespace ParetoPeeling

/-- The event-step expectation is the weighted update and sink expectation. -/
theorem integral_hammersleyEventStep (μ : Measure (FinitePointConfiguration ℝ)) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : unitInterval)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    (∫ q : FinitePointConfiguration ℝ × (Bool × ℝ), f (hammersleyEventStep q)
      ∂(μ.prod ((bernoulliMeasure true false p).prod ν))) =
    (p : ℝ) * (∫ x, ∫ A, f (FinitePointConfiguration.update (A, x)) ∂μ ∂ν) +
      (1 - (p : ℝ)) * ∫ A, f A.sink ∂μ := by
  let B := bernoulliMeasure true false p
  let N := B.prod ν
  let F : (FinitePointConfiguration ℝ × (Bool × ℝ)) → ℝ := fun q => f (hammersleyEventStep q)
  have hF : Measurable F := hf.comp measurable_hammersleyEventStep
  have hFi : Integrable F (μ.prod N) := (integrable_const C).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => hbound _)
  have hU : Measurable (fun q : FinitePointConfiguration ℝ × ℝ =>
      f (FinitePointConfiguration.update q)) := hf.comp FinitePointConfiguration.measurable_update
  have hUi : Integrable (fun q : FinitePointConfiguration ℝ × ℝ =>
      f (FinitePointConfiguration.update q)) (μ.prod ν) :=
    (integrable_const C).mono' hU.aestronglyMeasurable (Filter.Eventually.of_forall fun q => hbound _)
  have hSi : Integrable (fun A : FinitePointConfiguration ℝ => f A.sink) μ :=
    (integrable_const C).mono' (hf.comp FinitePointConfiguration.measurable_sink).aestronglyMeasurable
      (Filter.Eventually.of_forall fun A => hbound _)
  have hInner (A : FinitePointConfiguration ℝ) :
      (∫ e, f (hammersleyEventStep (A, e)) ∂N) =
        (p : ℝ) * (∫ x, f (FinitePointConfiguration.update (A, x)) ∂ν) +
          (1 - (p : ℝ)) * f A.sink := by
    have hm : Measurable (fun e : Bool × ℝ => f (hammersleyEventStep (A, e))) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun e : Bool × ℝ => f (hammersleyEventStep (A, e))) N :=
      (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun e => hbound _)
    rw [integral_prod _ hi, integral_bernoulliMeasure]
    simp [hammersleyEventStep, smul_eq_mul]
  rw [integral_prod _ hFi]
  change (∫ A, (∫ e, f (hammersleyEventStep (A, e)) ∂N) ∂μ) = _
  simp_rw [hInner]
  rw [integral_add (hUi.integral_prod_left.const_mul _) (hSi.const_mul _),
    integral_const_mul, integral_const_mul, ← integral_prod _ hUi, integral_prod_symm _ hUi]


/-- The probability of an update among update and sink events. -/
noncomputable def hammersleyUpdateProbability (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate) :
    unitInterval := ⟨rate * L / (rate * L + 1), by
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0 < rate * L + 1)).2
    linarith⟩

/-- The normalized event preserves bounded measurable expectations. -/
theorem poisson_uniform_event_expectation (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    (∫ q : FinitePointConfiguration ℝ × (Bool × ℝ), f (hammersleyEventStep q)
      ∂(μ.prod ((bernoulliMeasure true false p).prod ν))) = ∫ A, f A ∂μ := by
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  let p := hammersleyUpdateProbability L rate hL hrate
  haveI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  haveI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  change (∫ q : FinitePointConfiguration ℝ × (Bool × ℝ), f (hammersleyEventStep q)
      ∂(μ.prod ((bernoulliMeasure true false p).prod ν))) = ∫ A, f A ∂μ
  rw [integral_hammersleyEventStep μ ν p f C hf hbound]
  have hp : (p : ℝ) = rate * L / (rate * L + 1) := rfl
  have hp' : 1 - (p : ℝ) = 1 / (rate * L + 1) := by
    rw [hp]
    have hd : rate * L + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hp', hp]
  exact poisson_uniform_normalized_event_balance L rate hL hrate f C hf hbound


/-- Applying the kernel is the law of an independent event step. -/
theorem hammersleyEventKernel_bind (μ : Measure (FinitePointConfiguration ℝ)) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : unitInterval) :
    μ.bind (hammersleyEventKernel p ν) =
      (μ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyEventStep := by
  unfold hammersleyEventKernel
  rw [← Measure.map_comp μ _ measurable_hammersleyEventStep,
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]


/-- Uniform Poisson configurations are invariant under the event kernel. -/
theorem poisson_uniform_eventKernel_invariant (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate) :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    (hammersleyEventKernel p ν).Invariant μ := by
  classical
  dsimp only
  let ν := realIntervalLaw L
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  let p := hammersleyUpdateProbability L rate hL hrate
  let N := (bernoulliMeasure true false p).prod ν
  let D := (μ.prod N).map hammersleyEventStep
  haveI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  haveI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  haveI : IsProbabilityMeasure D := Measure.isProbabilityMeasure_map measurable_hammersleyEventStep.aemeasurable
  change (hammersleyEventKernel p ν).Invariant μ
  unfold Kernel.Invariant
  rw [hammersleyEventKernel_bind μ ν p]
  change D = μ
  ext S hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top D S) (measure_ne_top μ S)).mp
  let f : FinitePointConfiguration ℝ → ℝ := S.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hS
  have hb : ∀ A, ‖f A‖ ≤ (1 : ℝ) := by
    intro A
    by_cases hA : A ∈ S <;> simp [f, hA]
  have h := poisson_uniform_event_expectation L rate hL hrate f 1 hf hb
  change (∫ q : FinitePointConfiguration ℝ × (Bool × ℝ), f (hammersleyEventStep q)
      ∂(μ.prod N)) = ∫ A, f A ∂μ at h
  rw [← integral_map measurable_hammersleyEventStep.aemeasurable hf.aestronglyMeasurable] at h
  change (∫ A, f A ∂D) = ∫ A, f A ∂μ at h
  simpa only [f, integral_indicator_const _ hS, smul_eq_mul, mul_one, measureReal_def] using h

end ParetoPeeling
