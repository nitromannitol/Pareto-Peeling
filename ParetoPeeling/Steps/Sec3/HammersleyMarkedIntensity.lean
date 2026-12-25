import ParetoPeeling.Steps.Sec3.HammersleyMarkedCloud

/-! # Intensity of marked update points

Rectangles away from the sink line have the product intensity of event
times, update flags, and update locations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- A product of time and space sets, represented in the plane. -/
def planarCoordinateSet (A B : Set ℝ) : Set Plane := {z | z 0 ∈ A ∧ z 1 ∈ B}

/-- Coordinate product sets are measurable. -/
theorem measurableSet_planarCoordinateSet {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : MeasurableSet (planarCoordinateSet A B) := by
  have h0 : Measurable (fun z : Plane => z 0) := by fun_prop
  have h1 : Measurable (fun z : Plane => z 1) := by fun_prop
  exact (h0 hA).inter (h1 hB)

/-- Away from the sink line the marked intensity is the product of time,
update-flag, and spatial-location probabilities. -/
theorem hammersleyMarkedPoint_measure_coordinateSet (τ ν : Measure ℝ)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν] (p : unitInterval)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hBneg : (-1 : ℝ) ∉ B) :
    ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint)
      (planarCoordinateSet A B) = τ A * (unitInterval.toNNReal p : ℝ≥0∞) * ν B := by
  rw [Measure.map_apply measurable_hammersleyMarkedPoint (measurableSet_planarCoordinateSet hA hB)]
  have hpre : hammersleyMarkedPoint ⁻¹' planarCoordinateSet A B = A ×ˢ ({true} ×ˢ B) := by
    ext q
    rcases q with ⟨t, b, x⟩
    cases b <;> simp [hammersleyMarkedPoint, planarCoordinateSet, hBneg]
  rw [hpre, Measure.prod_prod, Measure.prod_prod,
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)]
  exact (mul_assoc _ _ _).symm

end ParetoPeeling
