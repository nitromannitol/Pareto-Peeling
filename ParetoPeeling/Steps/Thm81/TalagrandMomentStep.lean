import ParetoPeeling.Steps.Thm81.TalagrandMomentInterpolation

/-! # A one-step exponential-moment bound

The geometric induction estimate and moment interpolation give an upper
bound in terms of the two endpoint moments.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- A pointwise convex interpolation inequality transfers to exponential
moments with explicit upper bounds for the endpoint moments. -/
theorem integral_exp_le_of_weighted_bound
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω → ℝ) (θ k U V : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable (fun x => Real.exp (g x)) μ)
    (hh : Integrable (fun x => Real.exp (h x)) μ)
    (hmix : Integrable (fun x => Real.exp (θ * f x + (1 - θ) * g x)) μ)
    (hFpos : 0 < ∫ x, Real.exp (f x) ∂μ)
    (hGpos : 0 < ∫ x, Real.exp (g x) ∂μ)
    (hF : (∫ x, Real.exp (f x) ∂μ) ≤ U)
    (hG : (∫ x, Real.exp (g x) ∂μ) ≤ V)
    (hpoint : ∀ x, h x ≤ k + θ * f x + (1 - θ) * g x) :
    (∫ x, Real.exp (h x) ∂μ) ≤
      Real.exp k * Real.exp (θ * Real.log U + (1 - θ) * Real.log V) := by
  have hcomp : ∀ x, Real.exp (h x) ≤
      Real.exp k * Real.exp (θ * f x + (1 - θ) * g x) := by
    intro x
    calc
      _ ≤ Real.exp (k + (θ * f x + (1 - θ) * g x)) := by
        apply Real.exp_le_exp.mpr
        linarith [hpoint x]
      _ = _ := Real.exp_add _ _
  have hint := integral_mono hh (hmix.const_mul (Real.exp k)) hcomp
  rw [integral_const_mul] at hint
  have hinterp := integral_exp_weighted_le μ f g θ hθ0 hθ1 hf hg hmix hFpos hGpos
  have hlog : θ * Real.log (∫ x, Real.exp (f x) ∂μ) +
      (1 - θ) * Real.log (∫ x, Real.exp (g x) ∂μ) ≤
      θ * Real.log U + (1 - θ) * Real.log V :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hFpos hF) hθ0)
      (mul_le_mul_of_nonneg_left (Real.log_le_log hGpos hG) (sub_nonneg.mpr hθ1))
  have hexp := Real.exp_le_exp.mpr hlog
  exact hint.trans (mul_le_mul_of_nonneg_left (hinterp.trans hexp) (Real.exp_pos _).le)

end ParetoPeeling.HigherDim
