import ParetoPeeling.Steps.Thm81.TalagrandMomentInterpolation

/-! # Integrability of interpolated exponential moments

Weighted arithmetic-geometric mean bounds interpolated exponential
moments by the endpoint moments.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- Integrable endpoint exponential moments imply integrability of every
convex interpolation of their exponents. -/
theorem integrable_exp_weighted
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hf : Measurable f) (hg : Measurable g)
    (hF : Integrable (fun x => Real.exp (f x)) μ)
    (hG : Integrable (fun x => Real.exp (g x)) μ) :
    Integrable (fun x => Real.exp (θ * f x + (1 - θ) * g x)) μ := by
  have hm : Measurable (fun x => Real.exp (θ * f x + (1 - θ) * g x)) :=
    ((hf.const_mul θ).add (hg.const_mul (1 - θ))).exp
  have hupper := (hF.const_mul θ).add (hG.const_mul (1 - θ))
  apply hupper.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (p₁ := Real.exp (f x)) (p₂ := Real.exp (g x))
    hθ0 (sub_nonneg.mpr hθ1) (Real.exp_pos _).le (Real.exp_pos _).le (by ring)
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hgm
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  have heq : θ * f x + (1 - θ) * g x = f x * θ + g x * (1 - θ) := by ring
  rw [heq]
  exact hgm

end ParetoPeeling.HigherDim
