import ParetoPeeling.Steps.Sec3.HammersleyMarkedIntensity

/-! # Intensity of marked sink events

When update locations have no atom at the sink line, points on that line
come from sink flags and have the corresponding Bernoulli intensity.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- On the sink line, the marked intensity is the time law times the
probability of a sink flag. -/
theorem hammersleyMarkedPoint_measure_sinkLine (τ ν : Measure ℝ)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν] (p : unitInterval)
    {A : Set ℝ} (hA : MeasurableSet A) (hν : ν {-1} = 0) :
    ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint)
      (planarCoordinateSet A {-1}) = τ A * bernoulliMeasure true false p {false} := by
  rw [Measure.map_apply measurable_hammersleyMarkedPoint
    (measurableSet_planarCoordinateSet hA (measurableSet_singleton _))]
  have hpre : hammersleyMarkedPoint ⁻¹' planarCoordinateSet A {-1} =
      A ×ˢ (({false} ×ˢ Set.univ) ∪ ({true} ×ˢ ({-1} : Set ℝ))) := by
    ext q
    rcases q with ⟨t, b, x⟩
    cases b <;> simp [hammersleyMarkedPoint, planarCoordinateSet]
  have hd : Disjoint ({false} ×ˢ (Set.univ : Set ℝ)) ({true} ×ˢ ({-1} : Set ℝ)) := by
    apply Set.disjoint_left.mpr
    simp
  have hm : MeasurableSet ({true} ×ˢ ({-1} : Set ℝ)) :=
    (measurableSet_singleton true).prod (measurableSet_singleton _)
  rw [hpre, Measure.prod_prod, measure_union hd hm, Measure.prod_prod, Measure.prod_prod,
    hν, mul_zero, add_zero, measure_univ, mul_one]

end ParetoPeeling
