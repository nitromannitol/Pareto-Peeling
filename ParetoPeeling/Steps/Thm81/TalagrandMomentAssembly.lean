import ParetoPeeling.Steps.Thm81.TalagrandMomentStep
import ParetoPeeling.Steps.Thm81.TalagrandScalarProbability
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Scalar and integral bounds for product induction

These bounds cover a null fiber and the final integration of fiber bounds.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- A null fiber uses only the projection moment in the induction step. -/
theorem integral_exp_le_of_zero_fiber
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g h : Ω → ℝ)
    (p : ℝ) (hp : 0 < p)
    (hg : Integrable (fun x => Real.exp (g x)) μ)
    (hh : Integrable (fun x => Real.exp (h x)) μ)
    (hG : (∫ x, Real.exp (g x) ∂μ) ≤ p⁻¹)
    (hpoint : ∀ x, h x ≤ 1 / 4 + g x) :
    (∫ x, Real.exp (h x) ∂μ) ≤ 2 / p := by
  have hcomp : ∀ x, Real.exp (h x) ≤ Real.exp (1 / 4) * Real.exp (g x) := by
    intro x
    calc
      _ ≤ Real.exp (1 / 4 + g x) := Real.exp_le_exp.mpr (hpoint x)
      _ = _ := Real.exp_add _ _
  have hint := integral_mono hh (hg.const_mul (Real.exp (1 / 4))) hcomp
  rw [integral_const_mul] at hint
  have hquarter : Real.exp (1 / 4) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)
    norm_num at h
    linarith
  calc
    (∫ x, Real.exp (h x) ∂μ) ≤ Real.exp (1 / 4) * (∫ x, Real.exp (g x) ∂μ) := hint
    _ ≤ Real.exp (1 / 4) * p⁻¹ :=
      mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
    _ ≤ 2 * p⁻¹ := mul_le_mul_of_nonneg_right hquarter (inv_nonneg.mpr hp.le)
    _ = 2 / p := by rw [div_eq_mul_inv]

/-- Integrating the fiberwise bound gives the required reciprocal bound. -/
theorem integral_le_of_talagrand_fibers
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (q t : Ω → ℝ) (a p : ℝ) (ha : 0 < a) (hp : 0 < p)
    (hq : Integrable q μ) (ht : Integrable t μ)
    (hmean : (∫ x, q x ∂μ) = a)
    (hpoint : ∀ x, t x ≤ (2 - q x / p) / p) :
    (∫ x, t x ∂μ) ≤ a⁻¹ := by
  have hupper : Integrable (fun x => (2 - q x / p) / p) μ :=
    ((integrable_const (2 : ℝ)).sub (hq.div_const p)).div_const p
  have hint := integral_mono ht hupper hpoint
  have heq : (∫ x, (2 - q x / p) / p ∂μ) = (2 - a / p) / p := by
    rw [integral_div, integral_sub (integrable_const (2 : ℝ)) (hq.div_const p)]
    simp only [integral_const, probReal_univ, one_smul, integral_div, hmean]
  rw [heq] at hint
  exact hint.trans (talagrand_probability_ratio_bound ha hp)

end ParetoPeeling.HigherDim
