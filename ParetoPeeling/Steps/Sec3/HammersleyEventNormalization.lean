import ParetoPeeling.Steps.Sec3.HammersleyEventLocationLaw

/-! # Normalization of Hammersley event intensities

The event sampling probabilities normalize the update and sink intensities.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The update probability times the total event rate yields unit intensity
on the spatial interval. -/
theorem hammersley_update_normalization (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate) :
    ENNReal.ofReal (L + 1 / rate) *
        (unitInterval.toNNReal (hammersleyUpdateProbability L rate hL hrate) : ℝ≥0∞) *
        (ENNReal.ofReal L)⁻¹ = 1 := by
  have hL0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.mpr hL).ne'
  have hfin : ENNReal.ofReal (L + 1 / rate) *
      (unitInterval.toNNReal (hammersleyUpdateProbability L rate hL hrate) : ℝ≥0∞) *
      (ENNReal.ofReal L)⁻¹ ≠ ∞ := by finiteness
  apply (ENNReal.toReal_eq_toReal_iff' hfin (by simp)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ L + 1 / rate),
    ENNReal.toReal_ofReal hL.le]
  change (L + 1 / rate) * (rate * L / (rate * L + 1)) * L⁻¹ = 1
  have hden : rate * L + 1 ≠ 0 := by positivity
  field_simp

/-- The sink probability times the total event rate is the sink intensity. -/
theorem hammersley_sink_normalization (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate) :
    ENNReal.ofReal (L + 1 / rate) *
      (unitInterval.toNNReal (unitInterval.symm (hammersleyUpdateProbability L rate hL hrate)) : ℝ≥0∞) =
      ENNReal.ofReal (1 / rate) := by
  have hfin : ENNReal.ofReal (L + 1 / rate) *
      (unitInterval.toNNReal (unitInterval.symm (hammersleyUpdateProbability L rate hL hrate)) : ℝ≥0∞) ≠ ∞ := by
    finiteness
  apply (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ L + 1 / rate),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / rate)]
  change (L + 1 / rate) * (1 - rate * L / (rate * L + 1)) = 1 / rate
  have hden : rate * L + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Scaling the sampled event-location law by the total event rate gives the
spatial update intensity plus the sink atom. -/
theorem hammersley_uniform_sampleLocation_intensity (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate) :
    letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
    ENNReal.ofReal (L + 1 / rate) •
      (((bernoulliMeasure true false (hammersleyUpdateProbability L rate hL hrate)).prod
        (realIntervalLaw L)).map hammersleySampleLocation) =
      (volume : Measure ℝ).restrict (Ioc 0 L) + ENNReal.ofReal (1 / rate) • Measure.dirac (-1) := by
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  rw [hammersleySampleLocation_map]
  simp only [ENNReal.smul_def, realIntervalLaw, ProbabilityTheory.cond, Real.volume_Ioc, sub_zero,
    smul_add, smul_smul, ← mul_assoc, hammersley_update_normalization L rate hL hrate,
    hammersley_sink_normalization L rate hL hrate, one_smul]

end ParetoPeeling
