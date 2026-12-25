import ParetoPeeling.Steps.Sec3.HammersleyMarkedRestriction
import ParetoPeeling.Steps.Sec3.HammersleyUniformMarkedIntensity

/-! # The uniform planar sampling law

Independent uniform time and location samples map to normalized planar
volume on their coordinate rectangle.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The map from time-location pairs to the Euclidean plane preserves volume. -/
theorem measurePreserving_planarPoint :
    MeasurePreserving (fun q : ℝ × ℝ => pt q.1 q.2)
      ((volume : Measure ℝ).prod volume) (volume : Measure Plane) := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ)).symm
      ((volume : Measure ℝ).prod volume) (volume : Measure (Fin 2 → ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane)
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure Plane) := PiLp.volume_preserving_toLp (Fin 2)
  have h := h2.comp h1
  convert h using 1
  funext q
  rfl

/-- The product of normalized interval laws is normalized planar volume on
the corresponding rectangle. -/
theorem realIntervalLaw_prod_map_planarPoint (T L : ℝ) :
    ((realIntervalLaw T).prod (realIntervalLaw L)).map (fun q => pt q.1 q.2) =
      ((volume : Measure ℝ) (Ioc 0 T))⁻¹ • ((volume : Measure ℝ) (Ioc 0 L))⁻¹ •
        (volume : Measure Plane).restrict (planarCoordinateSet (Ioc 0 T) (Ioc 0 L)) := by
  have hS := measurableSet_planarCoordinateSet (A := Ioc 0 T) (B := Ioc 0 L)
    measurableSet_Ioc measurableSet_Ioc
  have hpre : (fun q : ℝ × ℝ => pt q.1 q.2) ⁻¹'
      planarCoordinateSet (Ioc 0 T) (Ioc 0 L) = Ioc 0 T ×ˢ Ioc 0 L := by
    ext q
    simp [planarCoordinateSet]
  rw [realIntervalLaw, realIntervalLaw, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.map_smul, Measure.map_smul, Measure.prod_restrict]
  rw [← hpre, ← Measure.restrict_map measurable_planarPoint hS, measurePreserving_planarPoint.map_eq]

end ParetoPeeling
