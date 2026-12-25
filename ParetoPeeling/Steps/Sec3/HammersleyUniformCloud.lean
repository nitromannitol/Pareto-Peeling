import ParetoPeeling.Steps.Sec3.HammersleyUniformPlanarLaw
import ParetoPeeling.Steps.Corrected.SharpnessP1Poisson

/-! # Uniform Hammersley update clouds

The update points of the marked construction form a unit-intensity planar
Poisson process on the time-location rectangle.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The marked event intensity restricted to the update box is planar volume. -/
theorem hammersley_uniform_markedIntensity_restrict (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    (((r : ℝ≥0∞) • ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint)).restrict
      (planarCoordinateSet (Ioc 0 T) (Ioc 0 L))) =
      (volume : Measure Plane).restrict (planarCoordinateSet (Ioc 0 T) (Ioc 0 L)) := by
  dsimp only
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let S := planarCoordinateSet (Ioc 0 T) (Ioc 0 L)
  have hS : MeasurableSet S := measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
  have hsink : ∀ t : ℝ, pt t (-1) ∉ S := by
    intro t h
    have h' : (0 : ℝ) < -1 := h.2.1
    linarith
  change (((r : ℝ≥0∞) • ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint)).restrict S) =
    (volume : Measure Plane).restrict S
  rw [Measure.restrict_smul, hammersleyMarkedPoint_restrict τ ν p hS hsink]
  change (r : ℝ≥0∞) • ((unitInterval.toNNReal p : ℝ≥0∞) •
    ((((realIntervalLaw T).prod (realIntervalLaw L)).map (fun q => pt q.1 q.2)).restrict S)) = _
  rw [realIntervalLaw_prod_map_planarPoint, Measure.restrict_smul, Measure.restrict_smul,
    Measure.restrict_restrict hS, inter_self]
  simp only [smul_smul]
  have hscalar : (r : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) *
      ((volume : Measure ℝ) (Ioc 0 T))⁻¹ * ((volume : Measure ℝ) (Ioc 0 L))⁻¹ = 1 := by
    rw [Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero]
    have hT0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT).ne'
    have hL0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.mpr hL).ne'
    have hfin : (r : ℝ≥0∞) * (unitInterval.toNNReal p : ℝ≥0∞) *
        (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal L)⁻¹ ≠ ∞ := by finiteness
    apply (ENNReal.toReal_eq_toReal_iff' hfin (by simp)).mp
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le,
      ENNReal.toReal_ofReal hL.le, ENNReal.toReal_one, ENNReal.coe_toReal, unitInterval.coe_toNNReal]
    change T * (L + 1 / rate) * (rate * L / (rate * L + 1)) * T⁻¹ * L⁻¹ = 1
    have hden : rate * L + 1 ≠ 0 := by positivity
    field_simp
  simp only [mul_assoc] at hscalar
  rw [hscalar, one_smul]

/-- The update points of the marked construction are a unit-intensity
Poisson cloud on the time-location rectangle. -/
theorem poisson_hammersleyUniform_updateCloud (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    let S := planarCoordinateSet (Ioc 0 T) (Ioc 0 L)
    IsPoissonPointProcess
      ((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
        (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν)))
      (fun q => PoissonConstruction.points
        (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) ∩ S)
      ((volume : Measure Plane).restrict S) := by
  dsimp only
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let S := planarCoordinateSet (Ioc 0 T) (Ioc 0 L)
  have hmarked := poisson_hammersleyMarkedCloud r τ ((bernoulliMeasure true false p).prod ν)
    (realIntervalLaw_singleton T)
  have hrestricted := sharpnessP1_poisson_restrict hmarked
    (measurableSet_planarCoordinateSet (A := Ioc 0 T) (B := Ioc 0 L) measurableSet_Ioc measurableSet_Ioc)
  rw [hammersley_uniform_markedIntensity_restrict T L rate hT hL hrate] at hrestricted
  exact hrestricted

end ParetoPeeling
