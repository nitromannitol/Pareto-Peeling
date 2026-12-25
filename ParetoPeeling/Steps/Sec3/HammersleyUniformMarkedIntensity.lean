import ParetoPeeling.Steps.Sec3.HammersleySinkIntensity

/-! # Intensities of uniform marked Hammersley events

With the stationary update/sink mixing probability and total event rate,
update rectangles have unit planar intensity and the sink has rate `1 / rate`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The total event mean on a time interval of length `T`. -/
noncomputable def hammersleyEventMean (T L rate : ℝ) (hT : 0 < T) (hL : 0 < L)
    (hrate : 0 < rate) : ℝ≥0 :=
  ⟨T * (L + 1 / rate), by positivity⟩

/-- The marked cloud has unit intensity on every subrectangle of the
positive time-space box. -/
theorem hammersley_uniform_markedIntensity_rectangle
    (T L rate a b c d : ℝ) (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ L) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    ((r : ℝ≥0∞) • ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint))
      (planarCoordinateSet (Ioc a b) (Ioc c d)) = ENNReal.ofReal ((b - a) * (d - c)) := by
  dsimp only
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  change ((r : ℝ≥0∞) • ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint))
      (planarCoordinateSet (Ioc a b) (Ioc c d)) = ENNReal.ofReal ((b - a) * (d - c))
  have hneg : (-1 : ℝ) ∉ Ioc c d := by
    intro h
    have := h.1
    linarith
  rw [Measure.smul_apply, smul_eq_mul, hammersleyMarkedPoint_measure_coordinateSet τ ν p
    measurableSet_Ioc measurableSet_Ioc hneg]
  have hfin : (r : ℝ≥0∞) * (τ (Ioc a b) * (unitInterval.toNNReal p : ℝ≥0∞) * ν (Ioc c d)) ≠ ∞ := by
    finiteness
  apply (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))]
  change (r : ℝ) * ((τ (Ioc a b)).toReal * (p : ℝ) * (ν (Ioc c d)).toReal) = _
  rw [← measureReal_def, ← measureReal_def,
    realIntervalLaw_real_Ioc hT ha hab hb, realIntervalLaw_real_Ioc hL hc hcd hd]
  change T * (L + 1 / rate) * ((b - a) / T * (rate * L / (rate * L + 1)) *
    ((d - c) / L)) = (b - a) * (d - c)
  have hden : rate * L + 1 ≠ 0 := by positivity
  field_simp

/-- The marked cloud has sink intensity `1 / rate` per unit time. -/
theorem hammersley_uniform_markedIntensity_sink
    (T L rate a b : ℝ) (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    ((r : ℝ≥0∞) • ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint))
      (planarCoordinateSet (Ioc a b) {-1}) = ENNReal.ofReal ((b - a) / rate) := by
  dsimp only
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  change ((r : ℝ≥0∞) • ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint))
      (planarCoordinateSet (Ioc a b) {-1}) = ENNReal.ofReal ((b - a) / rate)
  rw [Measure.smul_apply, smul_eq_mul, hammersleyMarkedPoint_measure_sinkLine τ ν p
    measurableSet_Ioc (realIntervalLaw_singleton L _)]
  have hfin : (r : ℝ≥0∞) * (τ (Ioc a b) * bernoulliMeasure true false p {false}) ≠ ∞ := by
    finiteness
  apply (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hab) hrate.le)]
  change (r : ℝ) * ((τ (Ioc a b)).toReal *
      (bernoulliMeasure true false p).real {false}) = _
  rw [← measureReal_def, realIntervalLaw_real_Ioc hT ha hab hb,
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp)]
  change T * (L + 1 / rate) * ((b - a) / T * (1 - rate * L / (rate * L + 1))) = (b - a) / rate
  have hden : rate * L + 1 ≠ 0 := by positivity
  field_simp
  ring

end ParetoPeeling
