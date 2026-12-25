import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # A square-root partition estimate

The reciprocal square-root sums appearing in Cator–Groeneboom (2005),
Corollary 2.1(ii), approach `2` after normalization.
-/

open Finset Filter Topology

namespace ParetoPeeling

/-- A reciprocal square root dominates the corresponding forward increment
of twice the square-root function. -/
theorem two_sqrt_increment_le_inv_sqrt (i : ℕ) :
    2 * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) ≤
      1 / Real.sqrt ((i : ℝ) + 1) := by
  have hx : 0 < Real.sqrt ((i : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hy : 0 ≤ Real.sqrt ((i : ℝ) + 2) := Real.sqrt_nonneg _
  have hx2 : (Real.sqrt ((i : ℝ) + 1)) ^ 2 = (i : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hy2 : (Real.sqrt ((i : ℝ) + 2)) ^ 2 = (i : ℝ) + 2 := Real.sq_sqrt (by positivity)
  apply (le_div_iff₀ hx).2
  nlinarith [sq_nonneg (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1))]

/-- The finite reciprocal square-root sum dominates the telescoping square-root
increment. -/
theorem sqrt_partition_sum_lower (k : ℕ) :
    2 * (Real.sqrt ((k : ℝ) + 1) - 1) ≤
      ∑ i ∈ Finset.range k, 1 / Real.sqrt ((i : ℝ) + 1) := by
  have h := Finset.sum_le_sum (s := Finset.range k) (fun i _ => two_sqrt_increment_le_inv_sqrt i)
  rw [← Finset.mul_sum] at h
  have htel : (∑ i ∈ Finset.range k,
      (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1))) = Real.sqrt ((k : ℝ) + 1) - 1 := by
    have h := Finset.sum_range_sub (fun i : ℕ => Real.sqrt ((i : ℝ) + 1)) k
    have htwo : (1 : ℝ) + 1 = 2 := by norm_num
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_assoc, htwo,
      Real.sqrt_one] using h
  rwa [htel] at h

/-- The normalized reciprocal square-root partition sum is at least
`2 - 2 / sqrt k`. -/
theorem sqrt_partition_sum_normalized_lower (k : ℕ) (hk : 0 < k) :
    2 - 2 / Real.sqrt k ≤
      ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k) := by
  have hk' : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hmono : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have h := div_le_div_of_nonneg_right (sqrt_partition_sum_lower k) hk'.le
  have hsum : (∑ i ∈ Finset.range k, 1 / Real.sqrt ((i : ℝ) + 1)) / Real.sqrt k =
      ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.sqrt_mul (by positivity : 0 ≤ (i : ℝ) + 1)]
    ring
  rw [hsum] at h
  have hfirst : 2 - 2 / Real.sqrt k ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - 1) / Real.sqrt k := by
    apply (le_div_iff₀ hk').2
    rw [sub_mul, div_mul_cancel₀ 2 (ne_of_gt hk')]
    nlinarith
  exact hfirst.trans h

/-- A reciprocal square root is bounded by twice the preceding square-root
increment. -/
theorem inv_sqrt_le_two_sqrt_increment (i : ℕ) :
    1 / Real.sqrt ((i : ℝ) + 1) ≤
      2 * (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ)) := by
  have hx : 0 < Real.sqrt ((i : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hy : 0 ≤ Real.sqrt (i : ℝ) := Real.sqrt_nonneg _
  have hx2 : (Real.sqrt ((i : ℝ) + 1)) ^ 2 = (i : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hy2 : (Real.sqrt (i : ℝ)) ^ 2 = i := Real.sq_sqrt (by positivity)
  apply (div_le_iff₀ hx).2
  nlinarith [sq_nonneg (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ))]

/-- The normalized reciprocal square-root partition sum is at most `2`. -/
theorem sqrt_partition_sum_normalized_upper (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k)) ≤ 2 := by
  have hk' : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have h := Finset.sum_le_sum (s := Finset.range k) (fun i _ => inv_sqrt_le_two_sqrt_increment i)
  rw [← Finset.mul_sum] at h
  have htel : (∑ i ∈ Finset.range k, (Real.sqrt ((i : ℝ) + 1) - Real.sqrt (i : ℝ))) = Real.sqrt k := by
    have h := Finset.sum_range_sub (fun i : ℕ => Real.sqrt (i : ℝ)) k
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, sub_zero] using h
  rw [htel] at h
  have hsum : (∑ i ∈ Finset.range k, 1 / Real.sqrt ((i : ℝ) + 1)) / Real.sqrt k =
      ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.sqrt_mul (by positivity : 0 ≤ (i : ℝ) + 1)]
    ring
  have hdiv := div_le_div_of_nonneg_right h hk'.le
  rw [hsum] at hdiv
  have heq : 2 * Real.sqrt k / Real.sqrt k = 2 := by field_simp
  simpa only [heq] using hdiv

/-- The unnormalized reciprocal-square-root sum is at most `2 sqrt k - 1`
when `k` is positive. -/
theorem sqrt_partition_sum_upper_sub_one (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), 1 / Real.sqrt ((i : ℝ) + 1)) ≤
      2 * Real.sqrt ((n : ℝ) + 1) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := inv_sqrt_le_two_sqrt_increment (n + 1)
    push_cast at h ⊢
    linarith

/-- The normalized partition sum differs from `2` by at least `1 / sqrt k`. -/
theorem sqrt_partition_sum_normalized_upper_sub (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k)) ≤
      2 - 1 / Real.sqrt k := by
  have hk' : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h := div_le_div_of_nonneg_right (sqrt_partition_sum_upper_sub_one n) hk'.le
  have hsum : (∑ i ∈ Finset.range (n + 1), 1 / Real.sqrt ((i : ℝ) + 1)) /
      Real.sqrt (n + 1 : ℕ) =
      ∑ i ∈ Finset.range (n + 1), 1 / Real.sqrt (((i : ℝ) + 1) * (n + 1)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.sqrt_mul (by positivity : 0 ≤ (i : ℝ) + 1)]
    push_cast
    ring
  rw [hsum] at h
  have heq : (2 * Real.sqrt ((n : ℝ) + 1) - 1) / Real.sqrt (n + 1 : ℕ) =
      2 - 1 / Real.sqrt (n + 1 : ℕ) := by
    push_cast
    field_simp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] using h.trans_eq heq

/-- The partition sums used in the lower bound converge to `2`. -/
theorem tendsto_sqrt_partition_sum :
    Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k))
      atTop (𝓝 2) := by
  have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlow : Tendsto (fun k : ℕ => 2 - 2 / Real.sqrt (k : ℝ)) atTop (𝓝 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (hsqrt.const_div_atTop 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact sqrt_partition_sum_normalized_lower k hk
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact sqrt_partition_sum_normalized_upper k hk

end ParetoPeeling
