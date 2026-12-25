import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Size bias of a Poisson count

The integration-by-parts identity for a Poisson random variable shifts its
argument by one. It is the count-level form of the Poisson insertion formula.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ParetoPeeling

/-- Multiplication by the count under a Poisson law is equivalent to adding
one to the argument and multiplying by the mean. -/
theorem integral_mul_poissonMeasure_eq (r : ℝ≥0) (f : ℕ → ℝ)
    (hf : Integrable (fun n : ℕ => (n : ℝ) * f n) (poissonMeasure r))
    (hshift : Integrable (fun n => f (n + 1)) (poissonMeasure r)) :
    (∫ n : ℕ, (n : ℝ) * f n ∂(poissonMeasure r)) =
      (r : ℝ) * ∫ n, f (n + 1) ∂(poissonMeasure r) := by
  rw [integral_poissonMeasure' hf, integral_poissonMeasure' hshift]
  have hs := (hasSum_integral_poissonMeasure hf).summable
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, smul_eq_mul, zero_add]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

end ParetoPeeling
