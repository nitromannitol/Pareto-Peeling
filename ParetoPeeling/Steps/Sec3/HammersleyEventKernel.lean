import ParetoPeeling.Steps.Sec3.HammersleyUpdateMeasurable
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Distributions.Bernoulli

/-! # A Hammersley event kernel

A random event applies either an ordinary update at a sampled location or a
boundary sink. The associated Markov kernel acts on finite configurations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal
namespace ParetoPeeling

/-- Apply an ordinary update when the flag is true, and a sink otherwise. -/
noncomputable def hammersleyEventStep (p : FinitePointConfiguration ℝ × (Bool × ℝ)) :
    FinitePointConfiguration ℝ :=
  if p.2.1 then FinitePointConfiguration.update (p.1, p.2.2)
  else p.1.sink

/-- The event update is jointly measurable. -/
theorem measurable_hammersleyEventStep : Measurable hammersleyEventStep := by
  unfold hammersleyEventStep
  apply Measurable.ite
  · exact measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  · exact FinitePointConfiguration.measurable_update.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  · exact FinitePointConfiguration.measurable_sink.comp measurable_fst

/-- The kernel of a Bernoulli choice between an update and a sink. -/
noncomputable def hammersleyEventKernel (p : unitInterval) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : Kernel (FinitePointConfiguration ℝ) (FinitePointConfiguration ℝ) :=
  (Kernel.id ×ₖ Kernel.const _ ((bernoulliMeasure true false p).prod ν)).map hammersleyEventStep

/-- The event kernel is a Markov kernel. -/
theorem hammersleyEventKernel_isMarkovKernel (p : unitInterval) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsMarkovKernel (hammersleyEventKernel p ν) := by
  unfold hammersleyEventKernel
  exact Kernel.IsMarkovKernel.map _ measurable_hammersleyEventStep


/-- The event kernel is the law of the event step with independent event data. -/
theorem hammersleyEventKernel_apply (p : unitInterval) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (A : FinitePointConfiguration ℝ) :
    hammersleyEventKernel p ν A =
      ((bernoulliMeasure true false p).prod ν).map (fun e => hammersleyEventStep (A, e)) := by
  unfold hammersleyEventKernel
  rw [Kernel.map_apply _ measurable_hammersleyEventStep, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod, Measure.map_map]
  · rfl
  · exact measurable_hammersleyEventStep
  · exact measurable_const.prodMk measurable_id

/-- The law of a finite Poisson sample in the counting configuration space. -/
noncomputable def poissonConfigurationLaw (r : ℝ≥0) (ν : Measure ℝ) :
    Measure (FinitePointConfiguration ℝ) :=
  ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).map FinitePointConfiguration.sample

/-- A Poisson configuration law is a probability measure. -/
theorem poissonConfigurationLaw_isProbabilityMeasure (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (poissonConfigurationLaw r ν) := by
  exact Measure.isProbabilityMeasure_map FinitePointConfiguration.measurable_sample.aemeasurable


/-- The expected number of Poisson points in a measurable set is its intensity. -/
theorem poissonConfigurationLaw_integral_count (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) {B : Set ℝ} (hB : MeasurableSet B) :
    (∫ A, (A.count B : ℝ) ∂(poissonConfigurationLaw r ν)) = (r : ℝ) * ν.real B := by
  have hmeas : Measurable (fun A : FinitePointConfiguration ℝ => (A.count B : ℝ)) :=
    Measurable.of_discrete.comp (FinitePointConfiguration.measurable_count hB)
  rw [poissonConfigurationLaw, integral_map FinitePointConfiguration.measurable_sample.aemeasurable
    hmeas.aestronglyMeasurable, ← integral_card_poisson_sample_filter r ν hna hB]
  apply integral_congr_ae
  filter_upwards [FinitePointConfiguration.sample_points_ae r ν hna] with p hp
  simp only [FinitePointConfiguration.count, hp]


/-- The point count in a measurable set has finite expectation. -/
theorem poissonConfigurationLaw_integrable_count (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) {B : Set ℝ} (hB : MeasurableSet B) :
    Integrable (fun A : FinitePointConfiguration ℝ => (A.count B : ℝ))
      (poissonConfigurationLaw r ν) := by
  have hmeas : Measurable (fun A : FinitePointConfiguration ℝ => (A.count B : ℝ)) :=
    Measurable.of_discrete.comp (FinitePointConfiguration.measurable_count hB)
  apply (integrable_map_measure hmeas.aestronglyMeasurable
    FinitePointConfiguration.measurable_sample.aemeasurable).2
  apply (integrable_card_poisson_sample_filter r ν hna hB).congr
  filter_upwards [FinitePointConfiguration.sample_points_ae r ν hna] with p hp
  simp only [Function.comp_apply, FinitePointConfiguration.count, hp]


/-- A measure invariant under one kernel step is invariant under every power. -/
theorem kernel_invariant_pow {α : Type*} [MeasurableSpace α] (κ : Kernel α α) (μ : Measure α)
    (h : κ.Invariant μ) (n : ℕ) : (κ ^ n).Invariant μ := by
  induction n with
  | zero =>
    change Kernel.Invariant Kernel.id μ
    exact Measure.id_comp
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp h

end ParetoPeeling
