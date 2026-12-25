import ParetoPeeling.Steps.Sec3.HammersleyPoissonFlux
import Mathlib.Probability.ConditionalProbability

/-! # Uniform particle samples on an interval

The normalized Lebesgue law on a bounded interval is nonatomic and gives
constant Poisson intensity. Its update and sink fluxes balance in expectation.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- Normalized Lebesgue measure on `(0, L]`. -/
noncomputable def realIntervalLaw (L : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Ioc 0 L)

/-- The normalized interval law is a probability measure when `L > 0`. -/
theorem realIntervalLaw_isProbabilityMeasure {L : ℝ} (hL : 0 < L) : IsProbabilityMeasure (realIntervalLaw L) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ioc]
    simp only [sub_zero]
    exact (ENNReal.ofReal_pos.mpr hL).ne'
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top

/-- The probability of a subinterval is its length divided by `L`. -/
theorem realIntervalLaw_real_Ioc {L y t : ℝ} (hL : 0 < L) (hy : 0 ≤ y) (hyt : y ≤ t) (ht : t ≤ L) :
    (realIntervalLaw L).real (Ioc y t) = (t - y) / L := by
  have hsub : Ioc y t ⊆ Ioc 0 L := Set.Ioc_subset_Ioc hy ht
  rw [measureReal_def, realIntervalLaw, cond_apply measurableSet_Ioc,
    Set.inter_eq_right.mpr hsub, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hyt)]
  simp only [sub_zero, ENNReal.toReal_ofReal hL.le]
  ring


/-- The normalized interval law has no atoms. -/
theorem realIntervalLaw_singleton (L x : ℝ) : realIntervalLaw L {x} = 0 := by
  rw [realIntervalLaw, cond_apply measurableSet_Ioc]
  have h : (volume : Measure ℝ) (Ioc 0 L ∩ {x}) = 0 :=
    measure_mono_null inter_subset_right (measure_singleton x)
  simp only [h, mul_zero]

/-- Poisson particles with constant interval intensity have balanced expected flux. -/
theorem poisson_uniform_hammersley_flux_balance (L rate t : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (ht0 : 0 ≤ t) (htL : t ≤ L) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    (∫ y in Ioc 0 t, ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).real
      {p : ℕ × (ℕ → ℝ) | ∀ x ∈ sampleFinset p.2 p.1, x ∉ Ioc y t}) =
    (1 / rate) * ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).real
      {p : ℕ × (ℕ → ℝ) | ∃ x ∈ sampleFinset p.2 p.1, x ∈ Ioc 0 t} := by
  dsimp only
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  apply poisson_sample_hammersley_flux_balance _ _ rate t hrate.ne' ht0
  intro y hy
  rw [realIntervalLaw_real_Ioc hL hy.1 hy.2 htL]
  change (rate * L) * ((t - y) / L) = rate * (t - y)
  field_simp

end ParetoPeeling
