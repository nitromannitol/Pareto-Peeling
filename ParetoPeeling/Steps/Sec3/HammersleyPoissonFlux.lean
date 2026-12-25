import ParetoPeeling.Steps.Sec3.PoissonSampleOccupancy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Expected flux balance for Poisson particles

For Poisson particles with constant intensity, the expected update flux into
an interval balances the removal rate of a sink at its left endpoint.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

/-- Integrating the Poisson gap probability gives the expected update flux. -/
theorem integral_exp_hammersley_flux (rate t : ℝ) (hrate : rate ≠ 0) :
    (∫ y in 0..t, Real.exp (-rate * (t - y))) =
      (1 - Real.exp (-rate * t)) / rate := by
  have heq : (fun y : ℝ => Real.exp (-rate * (t - y))) =
      fun y => Real.exp (rate * y - rate * t) := by
    funext y
    congr 1
    ring
  rw [heq, intervalIntegral.integral_comp_mul_sub Real.exp hrate (rate * t),
    integral_exp]
  simp only [mul_zero, zero_sub, sub_self, Real.exp_zero, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_comm, mul_neg]


/-- For a Poisson sample with constant intensity on an interval, the expected
update arrival rate equals the expected sink removal rate. -/
theorem poisson_sample_hammersley_flux_balance (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (rate t : ℝ) (hrate : rate ≠ 0) (ht : 0 ≤ t)
    (hmean : ∀ y ∈ Icc 0 t, (r : ℝ) * ν.real (Ioc y t) = rate * (t - y)) :
    (∫ y in Ioc 0 t, ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).real
      {p : ℕ × (ℕ → ℝ) | ∀ x ∈ sampleFinset p.2 p.1, x ∉ Ioc y t}) =
    (1 / rate) * ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).real
      {p : ℕ × (ℕ → ℝ) | ∃ x ∈ sampleFinset p.2 p.1, x ∈ Ioc 0 t} := by
  have hfull := hmean 0 ⟨le_rfl, ht⟩
  simp only [sub_zero] at hfull
  calc
    _ = ∫ y in Ioc 0 t, Real.exp (-rate * (t - y)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      dsimp only
      rw [poisson_sample_void_probability r ν measurableSet_Ioc]
      congr 1
      have h := hmean y ⟨le_of_lt hy.1, hy.2⟩
      nlinarith
    _ = (1 - Real.exp (-rate * t)) / rate := by
      rw [← intervalIntegral.integral_of_le ht]
      exact integral_exp_hammersley_flux rate t hrate
    _ = _ := by
      rw [poisson_sample_occupancy_probability r ν measurableSet_Ioc]
      have heq : -(r : ℝ) * ν.real (Ioc 0 t) = -rate * t := by nlinarith [hfull]
      rw [heq]
      ring

end ParetoPeeling
