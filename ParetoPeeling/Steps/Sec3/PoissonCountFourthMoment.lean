import ParetoPeeling.Steps.Sec3.PoissonCountVariance

/-! # Fourth centered moment of a Poisson count

The fourth centered moment gives summable deviation bounds for Poisson
counts whose means grow linearly along integer times.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace ParetoPeeling

/-- The third raw Poisson weight moment is summable. -/
theorem summable_cube_poissonWeight (s : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ 3 * LatticeProb.poissonWeight s n) := by
  refine (summable_nat_add_iff 1).1 ?_
  refine (((LatticeProb.summable_nat_sq_mul_poissonWeight s).add
    ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left 2)).add
    (LatticeProb.summable_poissonWeight s)).mul_left (2 * s) |>.congr fun n => ?_
  have h := LatticeProb.poissonWeight_succ_mul s n
  have heq : ((n + 1 : ℕ) : ℝ) ^ 3 * LatticeProb.poissonWeight s (n + 1) =
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * LatticeProb.poissonWeight s (n + 1)) := by
    push_cast
    ring
  rw [heq, h]
  ring

/-- The third raw Poisson weight moment. -/
theorem tsum_cube_poissonWeight (s : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 3 * LatticeProb.poissonWeight s n =
      (2 * s) ^ 3 + 3 * (2 * s) ^ 2 + 2 * s := by
  rw [(summable_cube_poissonWeight s).tsum_eq_zero_add]
  simp only [Nat.cast_zero]
  have hterm (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ 3 * LatticeProb.poissonWeight s (n + 1) =
      (2 * s) * ((n : ℝ) ^ 2 * LatticeProb.poissonWeight s n) +
      (2 * s * 2) * ((n : ℝ) * LatticeProb.poissonWeight s n) +
      (2 * s) * LatticeProb.poissonWeight s n := by
    have h := LatticeProb.poissonWeight_succ_mul s n
    have heq : ((n + 1 : ℕ) : ℝ) ^ 3 * LatticeProb.poissonWeight s (n + 1) =
        ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * LatticeProb.poissonWeight s (n + 1)) := by
      push_cast
      ring
    rw [heq, h]
    ring
  simp_rw [hterm]
  rw [Summable.tsum_add
    (((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (2 * s)).add
      ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left (2 * s * 2)))
    ((LatticeProb.summable_poissonWeight s).mul_left (2 * s)),
    Summable.tsum_add ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (2 * s))
      ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left (2 * s * 2)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    LatticeProb.tsum_nat_sq_mul_poissonWeight, LatticeProb.tsum_nat_mul_poissonWeight,
    LatticeProb.tsum_poissonWeight]
  ring

/-- The fourth raw Poisson weight moment is summable. -/
theorem summable_fourth_poissonWeight (s : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ 4 * LatticeProb.poissonWeight s n) := by
  refine (summable_nat_add_iff 1).1 ?_
  refine ((((summable_cube_poissonWeight s).add
    ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left 3)).add
    ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left 3)).add
    (LatticeProb.summable_poissonWeight s)).mul_left (2 * s) |>.congr fun n => ?_
  have h := LatticeProb.poissonWeight_succ_mul s n
  have heq : ((n + 1 : ℕ) : ℝ) ^ 4 * LatticeProb.poissonWeight s (n + 1) =
      ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * LatticeProb.poissonWeight s (n + 1)) := by
    push_cast
    ring
  rw [heq, h]
  ring

/-- The fourth raw Poisson weight moment. -/
theorem tsum_fourth_poissonWeight (s : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 4 * LatticeProb.poissonWeight s n =
      (2 * s) ^ 4 + 6 * (2 * s) ^ 3 + 7 * (2 * s) ^ 2 + 2 * s := by
  rw [(summable_fourth_poissonWeight s).tsum_eq_zero_add]
  simp only [Nat.cast_zero]
  have hterm (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ 4 * LatticeProb.poissonWeight s (n + 1) =
      (2 * s) * ((n : ℝ) ^ 3 * LatticeProb.poissonWeight s n) +
      (2 * s * 3) * ((n : ℝ) ^ 2 * LatticeProb.poissonWeight s n) +
      (2 * s * 3) * ((n : ℝ) * LatticeProb.poissonWeight s n) +
      (2 * s) * LatticeProb.poissonWeight s n := by
    have h := LatticeProb.poissonWeight_succ_mul s n
    have heq : ((n + 1 : ℕ) : ℝ) ^ 4 * LatticeProb.poissonWeight s (n + 1) =
        ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + 1) * LatticeProb.poissonWeight s (n + 1)) := by
      push_cast
      ring
    rw [heq, h]
    ring
  simp_rw [hterm]
  rw [Summable.tsum_add
    ((((summable_cube_poissonWeight s).mul_left (2 * s)).add
      ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (2 * s * 3))).add
      ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left (2 * s * 3)))
    ((LatticeProb.summable_poissonWeight s).mul_left (2 * s)),
    Summable.tsum_add
      (((summable_cube_poissonWeight s).mul_left (2 * s)).add
        ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (2 * s * 3)))
      ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left (2 * s * 3)),
    Summable.tsum_add ((summable_cube_poissonWeight s).mul_left (2 * s))
      ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (2 * s * 3)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_cube_poissonWeight, LatticeProb.tsum_nat_sq_mul_poissonWeight,
    LatticeProb.tsum_nat_mul_poissonWeight, LatticeProb.tsum_poissonWeight]
  ring

/-- The fourth centered Poisson weight moment is summable. -/
theorem summable_centered_fourth_poissonWeight (s : ℝ) :
    Summable (fun n : ℕ => LatticeProb.poissonWeight s n * ((n : ℝ) - 2 * s) ^ 4) := by
  refine (((((summable_fourth_poissonWeight s).sub
      ((summable_cube_poissonWeight s).mul_left (4 * (2 * s)))).add
      ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (6 * (2 * s) ^ 2))).sub
      ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left (4 * (2 * s) ^ 3))).add
      ((LatticeProb.summable_poissonWeight s).mul_left ((2 * s) ^ 4))).congr fun n => ?_
  ring

/-- The fourth centered Poisson weight moment equals `3r² + r`, where
`r = 2s`. -/
theorem tsum_centered_fourth_poissonWeight (s : ℝ) :
    ∑' n : ℕ, LatticeProb.poissonWeight s n * ((n : ℝ) - 2 * s) ^ 4 =
      3 * (2 * s) ^ 2 + 2 * s := by
  have heq (n : ℕ) : LatticeProb.poissonWeight s n * ((n : ℝ) - 2 * s) ^ 4 =
      (((n : ℝ) ^ 4 * LatticeProb.poissonWeight s n -
        (4 * (2 * s)) * ((n : ℝ) ^ 3 * LatticeProb.poissonWeight s n)) +
        (6 * (2 * s) ^ 2) * ((n : ℝ) ^ 2 * LatticeProb.poissonWeight s n) -
        (4 * (2 * s) ^ 3) * ((n : ℝ) * LatticeProb.poissonWeight s n)) +
        (2 * s) ^ 4 * LatticeProb.poissonWeight s n := by ring
  simp_rw [heq]
  rw [Summable.tsum_add
      ((((summable_fourth_poissonWeight s).sub
        ((summable_cube_poissonWeight s).mul_left (4 * (2 * s)))).add
        ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (6 * (2 * s) ^ 2))).sub
        ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left (4 * (2 * s) ^ 3)))
      ((LatticeProb.summable_poissonWeight s).mul_left ((2 * s) ^ 4)),
    Summable.tsum_sub
      (((summable_fourth_poissonWeight s).sub
        ((summable_cube_poissonWeight s).mul_left (4 * (2 * s)))).add
        ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (6 * (2 * s) ^ 2)))
      ((LatticeProb.summable_nat_mul_poissonWeight s).mul_left (4 * (2 * s) ^ 3)),
    Summable.tsum_add
      ((summable_fourth_poissonWeight s).sub ((summable_cube_poissonWeight s).mul_left (4 * (2 * s))))
      ((LatticeProb.summable_nat_sq_mul_poissonWeight s).mul_left (6 * (2 * s) ^ 2)),
    Summable.tsum_sub (summable_fourth_poissonWeight s)
      ((summable_cube_poissonWeight s).mul_left (4 * (2 * s))),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_fourth_poissonWeight, tsum_cube_poissonWeight,
    LatticeProb.tsum_nat_sq_mul_poissonWeight, LatticeProb.tsum_nat_mul_poissonWeight,
    LatticeProb.tsum_poissonWeight]
  ring

/-- The fourth power of a centered Poisson count is integrable. -/
theorem integrable_poisson_centered_fourth (r : ℝ≥0) :
    Integrable (fun n : ℕ => ((n : ℝ) - r) ^ 4) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := summable_centered_fourth_poissonWeight ((r : ℝ) / 2)
  convert h using 1
  ext n
  simp only [LatticeProb.poissonWeight, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) - r) ^ 4)]

/-- A Poisson count with mean `r` has fourth centered moment `3r² + r`. -/
theorem integral_poisson_centered_fourth (r : ℝ≥0) :
    (∫ n : ℕ, ((n : ℝ) - r) ^ 4 ∂(poissonMeasure r)) = 3 * (r : ℝ) ^ 2 + r := by
  rw [integral_poissonMeasure' (integrable_poisson_centered_fourth r)]
  have h := tsum_centered_fourth_poissonWeight ((r : ℝ) / 2)
  convert h using 1
  · apply tsum_congr
    intro n
    simp only [LatticeProb.poissonWeight, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      smul_eq_mul]
  · ring

/-- A fourth-moment deviation bound for a Poisson count. -/
theorem poisson_measure_deviation_fourth_le (r : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    (poissonMeasure r).real {n | a ≤ |(n : ℝ) - r|} ≤
      (3 * (r : ℝ) ^ 2 + r) / a ^ 4 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := poissonMeasure r) (f := fun n : ℕ => ((n : ℝ) - r) ^ 4)
    (Filter.Eventually.of_forall fun n => by positivity)
    (integrable_poisson_centered_fourth r) (a ^ 4)
  rw [integral_poisson_centered_fourth] at hm
  have heq : {n : ℕ | a ^ 4 ≤ ((n : ℝ) - r) ^ 4} =
      {n : ℕ | a ≤ |(n : ℝ) - r|} := by
    ext n
    simp only [Set.mem_setOf_eq]
    have hpow : ((n : ℝ) - r) ^ 4 = |(n : ℝ) - r| ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [hpow]
    exact (pow_le_pow_iff_left₀ ha.le (abs_nonneg _) (by norm_num : (4 : ℕ) ≠ 0))
  rw [heq] at hm
  exact (le_div_iff₀ (pow_pos ha 4)).2 (by simpa [mul_comm] using hm)

end ParetoPeeling
