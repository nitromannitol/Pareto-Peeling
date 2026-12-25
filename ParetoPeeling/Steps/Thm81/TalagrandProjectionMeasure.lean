import ParetoPeeling.Steps.Thm81.TalagrandSectionMeasure

/-! # Projection bounds for product events

The probability of a product event and each of its sections are bounded
by the probability of the projection.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- The product measure of an event is bounded by the first-coordinate
measure of its projection. -/
theorem measure_prod_le_fst_projection
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set (X × Y)) :
    (μ.prod ν) A ≤ μ (Prod.fst '' A) := by
  calc
    (μ.prod ν) A ≤ (μ.prod ν) ((Prod.fst '' A) ×ˢ Set.univ) := by
      apply measure_mono
      intro z hz
      exact ⟨⟨z, hz, rfl⟩, Set.mem_univ _⟩
    _ = μ (Prod.fst '' A) := by rw [Measure.prod_prod, measure_univ, mul_one]

/-- The probability of every section is bounded by the probability of the
projection, without requiring measurable sections. -/
theorem section_probability_le_projection
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (A : Set (X × Y)) (y : Y) :
    (μ ((fun x => (x, y)) ⁻¹' A)).toReal ≤ (μ (Prod.fst '' A)).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro x hx
  exact ⟨(x, y), hx, rfl⟩

end ParetoPeeling.HigherDim
