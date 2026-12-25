import ParetoPeeling.Statements.Thm81Replacement

/-! # Deterministic limit for the zero-gradient case (A0)

For `c ≥ 0` the rescaled floor `n ^ (-1/d) * ⌊n ^ (1/d) * c⌋` tends to `c`. This gives the limit of
the baseline `n ^ (-1/d) * k_n` with `k_n = ⌊n ^ (1/d) * c'⌋` used in the zero-gradient argument. -/

open Filter Topology

namespace ParetoPeeling.HigherDim

theorem tendsto_rescaled_floor {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (d : ℝ))) *
      ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ)) atTop (𝓝 c) := by
  have hp : (0 : ℝ) < 1 / (d : ℝ) := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => c - (n : ℝ) ^ (-(1 / (d : ℝ)))) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs0 : 0 ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg hn0.le _
    have hse : (n : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (-(1 / (d : ℝ))) = 1 := by
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    have hfl : (n : ℝ) ^ (1 / (d : ℝ)) * c - 1 ≤ ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / (d : ℝ)) * c)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfl hs0
    have key : (n : ℝ) ^ (-(1 / (d : ℝ))) * ((n : ℝ) ^ (1 / (d : ℝ)) * c - 1) =
        c - (n : ℝ) ^ (-(1 / (d : ℝ))) := by
      linear_combination c * hse
    linarith [key, hmul]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs0 : 0 ≤ (n : ℝ) ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg hn0.le _
    have hse : (n : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (-(1 / (d : ℝ))) = 1 := by
      rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    have he0 : 0 ≤ (n : ℝ) ^ (1 / (d : ℝ)) * c :=
      mul_nonneg (Real.rpow_nonneg hn0.le _) hc
    have hfl : ((⌊(n : ℝ) ^ (1 / (d : ℝ)) * c⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) * c :=
      Nat.floor_le he0
    have hmul := mul_le_mul_of_nonneg_left hfl hs0
    have key : (n : ℝ) ^ (-(1 / (d : ℝ))) * ((n : ℝ) ^ (1 / (d : ℝ)) * c) = c := by
      linear_combination c * hse
    linarith [key, hmul]

end ParetoPeeling.HigherDim
