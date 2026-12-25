import ParetoPeeling.Steps.Thm81.TranslatedGridChain
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exponential estimates for factorial chain tails. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- The exponential series supplies the factorial lower bound needed to
turn chain estimates into exponentially small exceptional probabilities. -/
theorem factorial_ge_pow_div_exp (r : ℕ) :
    ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have h := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have hexp : Real.exp (r : ℝ) = Real.exp 1 ^ r := by
    simp [← Real.exp_nat_mul]
  rw [hexp] at h
  rw [div_pow, div_le_iff₀ (pow_pos he _)]
  exact (div_le_iff₀ hf).mp h |>.trans_eq (by ring)

/-- A factorial chain tail is bounded by a geometric power once its
dimensionless intensity is bounded by the geometric base. -/
theorem factorial_chain_tail_le_geometric {d r : ℕ} {v b : ℝ}
    (hv : 0 ≤ v) (hr : 0 < r)
    (h : v * (Real.exp 1 / (r : ℝ)) ^ d ≤ b) :
    v ^ r / (r.factorial : ℝ) ^ d ≤ b ^ r := by
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hlo := factorial_ge_pow_div_exp r
  have hinv : (r.factorial : ℝ)⁻¹ ≤ (Real.exp 1 / (r : ℝ)) ^ r := by
    have ht := (inv_le_inv₀ hf (pow_pos (div_pos hr' he) r)).2 hlo
    rw [← inv_pow, inv_div] at ht
    exact ht
  have hbnd : v ^ r / (r.factorial : ℝ) ^ d ≤
      (v * (Real.exp 1 / (r : ℝ)) ^ d) ^ r := by
    calc
      _ = v ^ r * ((r.factorial : ℝ)⁻¹) ^ d := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ v ^ r * ((Real.exp 1 / (r : ℝ)) ^ r) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hf.le) hinv d)
          (pow_nonneg hv _)
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact hbnd.trans (pow_le_pow_left₀ (by positivity) h r)

/-- If the normalized intensity is at most `b`, the probability of a
chain of length `r` in a translated rectangle is at most `b ^ r`. -/
theorem poisson_restricted_translated_rectangle_chain_le_geometric
    {d r n : ℕ} (hd : 0 < d) (hr : 0 < r)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {U : Set (Space d)}
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (a q : Space d) (hq : ∀ j, 0 ≤ q j) (b : ℝ)
    (h : ((n : ℝ) * ∏ j, q j) * (Real.exp 1 / (r : ℝ)) ^ d ≤ b) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤ b ^ r := by
  apply (poisson_restricted_translated_rectangle_chain_le hd hX a q hq).trans
  apply factorial_chain_tail_le_geometric _ hr h
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => hq j)

end ParetoPeeling.HigherDim
