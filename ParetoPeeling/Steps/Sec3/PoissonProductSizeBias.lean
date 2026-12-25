import ParetoPeeling.Steps.Sec3.PoissonSizeBias
import Mathlib.MeasureTheory.Integral.Prod

/-! # Poisson size bias with an independent environment

The Poisson count insertion identity remains valid when the integrand also
uses an independent random variable.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ParetoPeeling

/-- Shifting a Poisson count in an integrand with an independent environment
is equivalent to biasing the original integrand by the count. -/
theorem integral_mul_poissonMeasure_prod_eq {Ω : Type*} [MeasurableSpace Ω]
    (r : ℝ≥0) (Q : Measure Ω) [SFinite Q] (f : ℕ × Ω → ℝ)
    (hf : Integrable (fun p : ℕ × Ω => (p.1 : ℝ) * f p) ((poissonMeasure r).prod Q))
    (hshift : Integrable (fun p : ℕ × Ω => f (p.1 + 1, p.2)) ((poissonMeasure r).prod Q)) :
    (∫ p, (p.1 : ℝ) * f p ∂((poissonMeasure r).prod Q)) =
      (r : ℝ) * ∫ p, f (p.1 + 1, p.2) ∂((poissonMeasure r).prod Q) := by
  rw [integral_prod_symm _ hf, integral_prod_symm _ hshift, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae, hshift.prod_left_ae] with ω hω hω'
  exact integral_mul_poissonMeasure_eq r (fun n => f (n, ω)) hω hω'

end ParetoPeeling
