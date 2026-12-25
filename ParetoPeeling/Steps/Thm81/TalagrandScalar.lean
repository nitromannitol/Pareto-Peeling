import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! # Scalar estimate for Talagrand's induction

This is the scalar optimization used in Talagrand (1995), Lemma 4.1.3,
written with the logarithmic parameter `t = -log r`.
-/

namespace ParetoPeeling.HigherDim

/-- A scalar estimate for the exponential moment induction. -/
theorem exists_talagrand_induction_weight {t : ℝ} (ht : 0 ≤ t) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (θ * t + (1 - θ) ^ 2 / 4) ≤ 2 - Real.exp (-t) := by
  by_cases hsmall : t ≤ 1 / 2
  · refine ⟨1 - 2 * t, ⟨by linarith, by linarith⟩, ?_⟩
    have hx0 : 0 ≤ t - t ^ 2 := by nlinarith
    have hx2 : t - t ^ 2 < 2 := by nlinarith [sq_nonneg t]
    have hd1 : 0 < 2 - (t - t ^ 2) := by linarith
    have hd2 : 0 < 1 + t + t ^ 2 / 2 := by positivity
    have hupper := Real.exp_le_two_add_div_two_sub hx0 hx2
    have hneg : Real.exp (-t) ≤ 1 / (1 + t + t ^ 2 / 2) := by
      rw [Real.exp_neg]
      simpa [one_div] using one_div_le_one_div_of_le hd2 (Real.quadratic_le_exp_of_nonneg ht)
    have hcomb : (2 + (t - t ^ 2)) / (2 - (t - t ^ 2)) +
        1 / (1 + t + t ^ 2 / 2) =
        ((2 + (t - t ^ 2)) * (1 + t + t ^ 2 / 2) + (2 - (t - t ^ 2))) /
          ((2 - (t - t ^ 2)) * (1 + t + t ^ 2 / 2)) := by
      simpa only [mul_one] using
        div_add_div (2 + (t - t ^ 2)) (1 : ℝ) (ne_of_gt hd1) (ne_of_gt hd2)
    have hrat : (2 + (t - t ^ 2)) / (2 - (t - t ^ 2)) +
        1 / (1 + t + t ^ 2 / 2) ≤ 2 := by
      rw [hcomb]
      apply (div_le_iff₀ (mul_pos hd1 hd2)).2
      nlinarith [mul_nonneg (sq_nonneg t) ht, sq_nonneg (t ^ 2)]
    have heq : (1 - 2 * t) * t + (1 - (1 - 2 * t)) ^ 2 / 4 = t - t ^ 2 := by ring
    rw [heq]
    linarith
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hquarter : Real.exp (1 / 4) ≤ 4 / 3 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h ⊢
      exact h
    have hneg : Real.exp (-t) ≤ 2 / 3 := by
      have hexp : (3 / 2 : ℝ) ≤ Real.exp t := by
        have h := Real.add_one_le_exp t
        linarith
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2) hexp
      simp only [one_div] at h
      rw [← Real.exp_neg] at h
      norm_num at h ⊢
      exact h
    simp only [zero_mul, sub_zero, one_pow, zero_add]
    linarith

/-- The quadratic estimate in the convex-distance product induction. -/
theorem talagrand_induction_quadratic_bound
    {u v a b θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (huv : u ^ 2 + v ^ 2 ≤ 1) :
    (u * (θ * a + (1 - θ) * b) + v * (1 - θ)) ^ 2 ≤
      θ * a ^ 2 + (1 - θ) * b ^ 2 + (1 - θ) ^ 2 := by
  have h1 : 0 ≤ ((θ * a + (1 - θ) * b) ^ 2 + (1 - θ) ^ 2) *
      (1 - u ^ 2 - v ^ 2) := by
    apply mul_nonneg
    · positivity
    · linarith
  have h2 : 0 ≤ θ * (1 - θ) * (a - b) ^ 2 :=
    mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (sq_nonneg _)
  nlinarith [sq_nonneg (u * (1 - θ) - v * (θ * a + (1 - θ) * b))]

end ParetoPeeling.HigherDim
