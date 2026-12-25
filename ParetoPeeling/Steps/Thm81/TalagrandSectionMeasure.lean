import ParetoPeeling.Steps.Thm81.TalagrandFubiniStep
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Integrals of product-section probabilities

For a measurable product event, its section probabilities are integrable
and their integral is the probability of the event.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- Section probabilities of a measurable product event are integrable. -/
theorem integrable_section_probability
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set (X × Y)) (hA : MeasurableSet A) :
    Integrable (fun y => (μ ((fun x => (x, y)) ⁻¹' A)).toReal) ν := by
  have hm : Measurable (fun y => μ ((fun x => (x, y)) ⁻¹' A)) :=
    measurable_measure_prodMk_right hA
  apply Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact measureReal_le_one

/-- Integrating section probabilities recovers the product-event probability. -/
theorem integral_section_probability
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set (X × Y)) (hA : MeasurableSet A) :
    (∫ y, (μ ((fun x => (x, y)) ⁻¹' A)).toReal ∂ν) = ((μ.prod ν) A).toReal := by
  have hm : Measurable (fun y => μ ((fun x => (x, y)) ⁻¹' A)) :=
    measurable_measure_prodMk_right hA
  rw [Measure.prod_apply_symm hA]
  exact integral_toReal hm.aemeasurable (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)

end ParetoPeeling.HigherDim
