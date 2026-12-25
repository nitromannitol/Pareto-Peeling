import ParetoPeeling.Steps.Sec3.HammersleySampledIntegrability

/-! # Mean stationary particle count after chronological events

The invariant Poisson configuration law gives the same finite particle mean
after any independent random collection of chronologically sorted events.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- Evolve an initial configuration through independently sampled events in
the order determined by their times. -/
noncomputable def hammersleyChronologicalFinal
    (q : ((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ)) :
    FinitePointConfiguration ℝ :=
  hammersleyEventPrefix q.1.2 (fun i => q.2 (chronologicalSampleOrder q.1.1.1 q.1.1.2 i)) q.1.1.1

/-- The final chronological configuration is measurable. -/
theorem measurable_hammersleyChronologicalFinal : Measurable hammersleyChronologicalFinal := by
  have horder (i : ℕ) : Measurable (fun q : ((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) =>
      chronologicalSampleOrder q.1.1 q.1.2 i) := by
    have h : Measurable (fun p : ℕ × (ℕ → ℝ) => chronologicalSampleOrder p.1 p.2 i) := by
      apply measurable_from_prod_countable_right
      intro n
      exact measurable_chronologicalSampleOrder n i
    exact h.comp measurable_fst
  have hseq : Measurable (fun q : ((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ) =>
      fun i => q.2 (chronologicalSampleOrder q.1.1.1 q.1.1.2 i)) := by
    apply measurable_pi_lambda
    intro i
    exact measurable_sequence_eval.comp (measurable_snd.prodMk ((horder i).comp measurable_fst))
  exact measurable_hammersleyEventPrefix_random.comp
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk hseq))

/-- The total number of points in a finite configuration is measurable. -/
theorem measurable_finitePointConfiguration_card :
    Measurable (fun A : FinitePointConfiguration ℝ => (A.points.card : ℝ)) := by
  have h : Measurable (fun A : FinitePointConfiguration ℝ => (A.count Set.univ : ℝ)) :=
    Measurable.of_discrete.comp (FinitePointConfiguration.measurable_count (B := Set.univ) MeasurableSet.univ)
  simpa [FinitePointConfiguration.count] using h

/-- An independent stationary configuration has finite mean `rate * L`
after the chronological event evolution. -/
theorem poisson_uniform_chronologicalFinal_mean (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (ρ : Measure (ℕ × (ℕ → ℝ))) [IsProbabilityMeasure ρ] :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    let Q := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
    Integrable (fun q => (hammersleyChronologicalFinal q).points.card :
      (((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ)) → ℝ) ((ρ.prod μ).prod Q) ∧
    (∫ q, ((hammersleyChronologicalFinal q).points.card : ℝ) ∂((ρ.prod μ).prod Q)) = rate * L := by
  dsimp only
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  letI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  let p := hammersleyUpdateProbability L rate hL hrate
  let Q := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
  let P := (ρ.prod μ).prod Q
  have hstat : P.map hammersleyChronologicalFinal = μ :=
    poisson_uniform_hammersleyEventPrefix_chronological_law L rate hL hrate ρ
  have hI : Integrable (fun A : FinitePointConfiguration ℝ => (A.points.card : ℝ)) μ := by
    have h := poissonConfigurationLaw_integrable_count r ν (realIntervalLaw_singleton L) MeasurableSet.univ
    simpa [FinitePointConfiguration.count] using h
  have hmean : (∫ A : FinitePointConfiguration ℝ, (A.points.card : ℝ) ∂μ) = rate * L := by
    have h := poissonConfigurationLaw_integral_count r ν (realIntervalLaw_singleton L) MeasurableSet.univ
    change (∫ A : FinitePointConfiguration ℝ, (A.points.card : ℝ) ∂(poissonConfigurationLaw r ν)) = (r : ℝ)
    simpa [FinitePointConfiguration.count] using h
  change Integrable (fun q => ((hammersleyChronologicalFinal q).points.card : ℝ)) P ∧
    (∫ q, ((hammersleyChronologicalFinal q).points.card : ℝ) ∂P) = rate * L
  constructor
  · apply (integrable_map_measure measurable_finitePointConfiguration_card.aestronglyMeasurable
      measurable_hammersleyChronologicalFinal.aemeasurable).mp
    rwa [hstat]
  · rw [← integral_map measurable_hammersleyChronologicalFinal.aemeasurable
      measurable_finitePointConfiguration_card.aestronglyMeasurable, hstat, hmean]

end ParetoPeeling
