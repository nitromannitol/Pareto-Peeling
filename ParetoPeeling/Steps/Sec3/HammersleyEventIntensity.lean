import ParetoPeeling.Steps.Sec3.HammersleyEventNormalization

/-! # The marked Hammersley event intensity

The planar cloud and the independent sampled-event construction have the
same finite marked intensity.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- Normalizing and then rescaling uniform time recovers Lebesgue measure. -/
theorem realIntervalLaw_smul (T : ℝ) (hT : 0 < T) :
    ENNReal.ofReal T • realIntervalLaw T = (volume : Measure ℝ).restrict (Ioc 0 T) := by
  rw [realIntervalLaw, ProbabilityTheory.cond, Real.volume_Ioc]
  simp only [sub_zero, smul_smul]
  rw [ENNReal.mul_inv_cancel ((ENNReal.ofReal_pos.mpr hT).ne') ENNReal.ofReal_ne_top, one_smul]

/-- Restricting planar volume to a coordinate rectangle commutes with the
product-coordinate map. -/
theorem volume_restrict_planarCoordinateSet (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((volume : Measure ℝ).restrict A |>.prod ((volume : Measure ℝ).restrict B)).map
      (fun q => pt q.1 q.2) =
      (volume : Measure Plane).restrict (planarCoordinateSet A B) := by
  have hpre : (fun q : ℝ × ℝ => pt q.1 q.2) ⁻¹' planarCoordinateSet A B = A ×ˢ B := by
    ext q
    simp [planarCoordinateSet]
  rw [Measure.prod_restrict, ← hpre,
    ← Measure.restrict_map measurable_planarPoint (measurableSet_planarCoordinateSet hA hB),
    measurePreserving_planarPoint.map_eq]

/-- Encoding the bounded planar cloud is the product of time Lebesgue
measure and the encoded spatial measure. -/
theorem hammersleyEventPoint_intensity_product (T L rate : ℝ) :
    ((volume : Measure Plane).restrict
      (planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L))).map hammersleyEventPoint =
    (((volume : Measure ℝ).restrict (Ioc 0 T)).prod
      (((volume : Measure ℝ).restrict (Ioc (-(1 / rate)) L)).map hammersleyEventLocation)).map
        (fun q => pt q.1 q.2) := by
  rw [← volume_restrict_planarCoordinateSet _ _ measurableSet_Ioc measurableSet_Ioc,
    Measure.map_map measurable_hammersleyEventPoint measurable_planarPoint,
    ← Measure.map_id (μ := (volume : Measure ℝ).restrict (Ioc 0 T)),
    Measure.map_prod_map _ _ measurable_id measurable_hammersleyEventLocation,
    Measure.map_map measurable_planarPoint (measurable_id.prodMap measurable_hammersleyEventLocation)]
  simp only [Measure.map_id]
  congr 1

/-- The sampled marked cloud factors into its time law and event-location law. -/
theorem hammersleyMarkedPoint_intensity_product (τ : Measure ℝ) (ν : Measure (Bool × ℝ))
    [SFinite τ] [SFinite ν] :
    (τ.prod ν).map hammersleyMarkedPoint =
      (τ.prod (ν.map hammersleySampleLocation)).map (fun q => pt q.1 q.2) := by
  rw [← Measure.map_id (μ := τ), Measure.map_prod_map _ _ measurable_id measurable_hammersleySampleLocation,
    Measure.map_map measurable_planarPoint (measurable_id.prodMap measurable_hammersleySampleLocation)]
  simp only [Measure.map_id]
  congr 1

/-- The mapped planar strip and the Poisson-sampled marked events have the
same complete intensity measure. -/
theorem hammersley_uniform_event_intensity_eq (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate) :
    letI : IsProbabilityMeasure (realIntervalLaw T) := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
    ((volume : Measure Plane).restrict
      (planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L))).map hammersleyEventPoint =
      (hammersleyEventMean T L rate hT hL hrate : ℝ≥0∞) •
        (((realIntervalLaw T).prod ((bernoulliMeasure true false
          (hammersleyUpdateProbability L rate hL hrate)).prod (realIntervalLaw L))).map
            hammersleyMarkedPoint) := by
  letI : IsProbabilityMeasure (realIntervalLaw T) := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  let τ := realIntervalLaw T
  let ν := (bernoulliMeasure true false (hammersleyUpdateProbability L rate hL hrate)).prod (realIntervalLaw L)
  have hscalar : (hammersleyEventMean T L rate hT hL hrate : ℝ≥0∞) =
      ENNReal.ofReal T * ENNReal.ofReal (L + 1 / rate) := by
    rw [← ENNReal.ofReal_mul hT.le]
    exact (@ENNReal.ofReal_coe_nnreal (hammersleyEventMean T L rate hT hL hrate)).symm
  have hloc : ENNReal.ofReal (L + 1 / rate) • (ν.map hammersleySampleLocation) =
      ((volume : Measure ℝ).restrict (Ioc (-(1 / rate)) L)).map hammersleyEventLocation := by
    rw [hammersleyEventLocation_map L rate hL.le hrate]
    exact hammersley_uniform_sampleLocation_intensity L rate hL hrate
  have hprod : ((volume : Measure ℝ).restrict (Ioc 0 T)).prod
      (((volume : Measure ℝ).restrict (Ioc (-(1 / rate)) L)).map hammersleyEventLocation) =
      (hammersleyEventMean T L rate hT hL hrate : ℝ≥0∞) •
        (τ.prod (ν.map hammersleySampleLocation)) := by
    rw [← realIntervalLaw_smul T hT, ← hloc, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul, ← hscalar]
  rw [hammersleyEventPoint_intensity_product, hprod, Measure.map_smul,
    ← hammersleyMarkedPoint_intensity_product]

end ParetoPeeling
