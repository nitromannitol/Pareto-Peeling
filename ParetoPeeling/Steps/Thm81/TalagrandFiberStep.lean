import ParetoPeeling.Steps.Thm81.TalagrandMomentStep
import ParetoPeeling.Steps.Thm81.TalagrandScalar

/-! # The positive-fiber exponential-moment step

The scalar estimate and moment interpolation give Talagrand's
one-coordinate induction bound for a positive fiber probability.
-/

open MeasureTheory

namespace ParetoPeeling.HigherDim

/-- The exponential-moment estimate for a positive fiber probability ratio. -/
theorem integral_exp_le_of_positive_fiber
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g h : Ω → ℝ)
    (p r : ℝ) (hp : 0 < p) (hr : 0 < r) (hr1 : r ≤ 1)
    (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable (fun x => Real.exp (g x)) μ)
    (hh : Integrable (fun x => Real.exp (h x)) μ)
    (hmix : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x => Real.exp (θ * f x + (1 - θ) * g x)) μ)
    (hFpos : 0 < ∫ x, Real.exp (f x) ∂μ)
    (hGpos : 0 < ∫ x, Real.exp (g x) ∂μ)
    (hF : (∫ x, Real.exp (f x) ∂μ) ≤ (p * r)⁻¹)
    (hG : (∫ x, Real.exp (g x) ∂μ) ≤ p⁻¹)
    (hpoint : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      h x ≤ (1 - θ) ^ 2 / 4 + θ * f x + (1 - θ) * g x) :
    (∫ x, Real.exp (h x) ∂μ) ≤ (2 - r) / p := by
  obtain ⟨θ, hθ, hscalar⟩ :=
    exists_talagrand_induction_weight (neg_nonneg.mpr (Real.log_nonpos hr.le hr1))
  let k : ℝ := (1 - θ) ^ 2 / 4
  have hstep := integral_exp_le_of_weighted_bound μ f g h θ k (p * r)⁻¹ p⁻¹
    hθ.1 hθ.2 hf hg hh (hmix θ hθ) hFpos hGpos hF hG (hpoint θ hθ)
  have halg : k + (θ * Real.log ((p * r)⁻¹) + (1 - θ) * Real.log p⁻¹) =
      -Real.log p + (θ * (-Real.log r) + k) := by
    rw [Real.log_inv, Real.log_inv, Real.log_mul (ne_of_gt hp) (ne_of_gt hr)]
    ring
  have hexp : Real.exp k *
      Real.exp (θ * Real.log ((p * r)⁻¹) + (1 - θ) * Real.log p⁻¹) =
      p⁻¹ * Real.exp (θ * (-Real.log r) + k) := by
    rw [← Real.exp_add, halg, Real.exp_add, Real.exp_neg, Real.exp_log hp]
  rw [hexp] at hstep
  have hscalar' : Real.exp (θ * (-Real.log r) + k) ≤ 2 - r := by
    simpa only [k, neg_neg, Real.exp_log hr] using hscalar
  calc
    (∫ x, Real.exp (h x) ∂μ) ≤ p⁻¹ * Real.exp (θ * (-Real.log r) + k) := hstep
    _ ≤ p⁻¹ * (2 - r) := mul_le_mul_of_nonneg_left hscalar' (inv_nonneg.mpr hp.le)
    _ = (2 - r) / p := by rw [div_eq_mul_inv, mul_comm]

end ParetoPeeling.HigherDim
