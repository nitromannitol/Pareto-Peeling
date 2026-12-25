import ParetoPeeling.Steps.Thm81.TalagrandScalar

/-! # Scalar probability estimate for the product induction

The logarithmic form of Talagrand's scalar estimate gives the bound for
a ratio of probabilities.
-/

namespace ParetoPeeling.HigherDim

/-- Talagrand's scalar induction estimate for a positive probability ratio. -/
theorem exists_talagrand_probability_weight {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      r ^ (-θ) * Real.exp ((1 - θ) ^ 2 / 4) ≤ 2 - r := by
  obtain ⟨θ, hθ, hbound⟩ :=
    exists_talagrand_induction_weight (neg_nonneg.mpr (Real.log_nonpos hr0.le hr1))
  refine ⟨θ, hθ, ?_⟩
  have heq : r ^ (-θ) * Real.exp ((1 - θ) ^ 2 / 4) =
      Real.exp (θ * (-Real.log r) + (1 - θ) ^ 2 / 4) := by
    rw [Real.rpow_def_of_pos hr0, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  simpa only [neg_neg, Real.exp_log hr0] using hbound

/-- The final scalar comparison in the product-moment induction. -/
theorem talagrand_probability_ratio_bound {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    (2 - a / p) / p ≤ a⁻¹ := by
  have hx : (a / p) * (2 - a / p) ≤ 1 := by
    nlinarith [sq_nonneg (a / p - 1)]
  have hd := div_le_div_of_nonneg_right hx ha.le
  have heq : ((a / p) * (2 - a / p)) / a = (2 - a / p) / p := by
    field_simp [ne_of_gt ha, ne_of_gt hp]
  rw [heq] at hd
  simpa only [one_div] using hd

end ParetoPeeling.HigherDim
