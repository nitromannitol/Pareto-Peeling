import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Interpolation of exponential moments

The weighted geometric-mean bound gives the Hölder step used in the
convex-distance product induction.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- A normalized exponential interpolation bound. -/
theorem exp_weighted_normalized_le
    (u v U V θ : ℝ) (hU : 0 < U) (hV : 0 < V) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp (-(θ * Real.log U + (1 - θ) * Real.log V)) *
        Real.exp (θ * u + (1 - θ) * v) ≤
      (θ / U) * Real.exp u + ((1 - θ) / V) * Real.exp v := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (p₁ := Real.exp (u - Real.log U)) (p₂ := Real.exp (v - Real.log V))
    hθ0 (sub_nonneg.mpr hθ1) (Real.exp_pos _).le (Real.exp_pos _).le (by ring)
  have hp1 : (Real.exp (u - Real.log U)) ^ θ =
      Real.exp (θ * (u - Real.log U)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hp2 : (Real.exp (v - Real.log V)) ^ (1 - θ) =
      Real.exp ((1 - θ) * (v - Real.log V)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hp1, hp2, ← Real.exp_add] at hgm
  have hid : θ * (u - Real.log U) + (1 - θ) * (v - Real.log V) =
      -(θ * Real.log U + (1 - θ) * Real.log V) + (θ * u + (1 - θ) * v) := by ring
  rw [hid, Real.exp_add, Real.exp_sub, Real.exp_sub,
    Real.exp_log hU, Real.exp_log hV] at hgm
  convert hgm using 1
  ring

/-- Exponential moments interpolate by the weighted geometric mean of the
two endpoint moments, assuming the displayed integrals are integrable. -/
theorem integral_exp_weighted_le
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (u v : Ω → ℝ)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : Integrable (fun x => Real.exp (u x)) μ)
    (hv : Integrable (fun x => Real.exp (v x)) μ)
    (hmix : Integrable (fun x => Real.exp (θ * u x + (1 - θ) * v x)) μ)
    (hU : 0 < ∫ x, Real.exp (u x) ∂μ)
    (hV : 0 < ∫ x, Real.exp (v x) ∂μ) :
    (∫ x, Real.exp (θ * u x + (1 - θ) * v x) ∂μ) ≤
      Real.exp (θ * Real.log (∫ x, Real.exp (u x) ∂μ) +
        (1 - θ) * Real.log (∫ x, Real.exp (v x) ∂μ)) := by
  let U := ∫ x, Real.exp (u x) ∂μ
  let V := ∫ x, Real.exp (v x) ∂μ
  let L := θ * Real.log U + (1 - θ) * Real.log V
  let C := Real.exp (-L)
  have hpoint : ∀ x, C * Real.exp (θ * u x + (1 - θ) * v x) ≤
      (θ / U) * Real.exp (u x) + ((1 - θ) / V) * Real.exp (v x) := by
    intro x
    exact exp_weighted_normalized_le (u x) (v x) U V θ hU hV hθ0 hθ1
  have hl := hmix.const_mul C
  have hr := (hu.const_mul (θ / U)).add (hv.const_mul ((1 - θ) / V))
  have hint := integral_mono hl hr hpoint
  change (∫ x, C * Real.exp (θ * u x + (1 - θ) * v x) ∂μ) ≤
    ∫ x, (θ / U) * Real.exp (u x) + ((1 - θ) / V) * Real.exp (v x) ∂μ at hint
  rw [integral_const_mul, integral_add (hu.const_mul (θ / U))
    (hv.const_mul ((1 - θ) / V)), integral_const_mul, integral_const_mul] at hint
  have hnorm1 : (θ / U) * U = θ := div_mul_cancel₀ θ (ne_of_gt hU)
  have hnorm2 : ((1 - θ) / V) * V = 1 - θ := div_mul_cancel₀ (1 - θ) (ne_of_gt hV)
  change C * (∫ x, Real.exp (θ * u x + (1 - θ) * v x) ∂μ) ≤
    (θ / U) * U + ((1 - θ) / V) * V at hint
  rw [hnorm1, hnorm2] at hint
  have hone : C * (∫ x, Real.exp (θ * u x + (1 - θ) * v x) ∂μ) ≤ 1 := by linarith
  have hfactor : C * Real.exp L = 1 := by
    dsimp [C]
    rw [← Real.exp_add]
    simp
  change (∫ x, Real.exp (θ * u x + (1 - θ) * v x) ∂μ) ≤ Real.exp L
  calc
    _ = (C * Real.exp L) * (∫ x, Real.exp (θ * u x + (1 - θ) * v x) ∂μ) := by
      rw [hfactor, one_mul]
    _ = (C * (∫ x, Real.exp (θ * u x + (1 - θ) * v x) ∂μ)) * Real.exp L := by ring
    _ ≤ 1 * Real.exp L := mul_le_mul_of_nonneg_right hone (Real.exp_pos _).le
    _ = Real.exp L := one_mul _

end ParetoPeeling.HigherDim
