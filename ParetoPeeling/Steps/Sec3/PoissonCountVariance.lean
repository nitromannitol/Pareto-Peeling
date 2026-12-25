import LatticeProb.Prob.PoissonClock
import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Variance of a Poisson count

The centered second moment and Chebyshev bound for a Poisson count hold for
any nonnegative parameter.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ParetoPeeling

/-- The squared centered count is integrable under a Poisson law. -/
theorem integrable_poisson_centered_sq (r : ℝ≥0) :
    Integrable (fun n : ℕ => ((n : ℝ) - r) ^ 2) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := LatticeProb.summable_centered_sq ((r : ℝ) / 2)
  convert h using 1
  ext n
  simp only [LatticeProb.poissonWeight, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg ((n : ℝ) - r))]

/-- The variance of a Poisson count is its parameter. -/
theorem integral_poisson_centered_sq (r : ℝ≥0) :
    (∫ n : ℕ, ((n : ℝ) - r) ^ 2 ∂(poissonMeasure r)) = r := by
  rw [integral_poissonMeasure' (integrable_poisson_centered_sq r)]
  have h := LatticeProb.tsum_centered_sq ((r : ℝ) / 2)
  convert h using 1
  · apply tsum_congr
    intro n
    simp only [LatticeProb.poissonWeight, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      smul_eq_mul]
  · ring

/-- Chebyshev's bound for a Poisson count with a positive deviation threshold. -/
theorem poisson_measure_deviation_le (r : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    (poissonMeasure r).real {n | a ≤ |(n : ℝ) - r|} ≤ (r : ℝ) / a ^ 2 := by
  have hi := integrable_poisson_centered_sq r
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := poissonMeasure r) (f := fun n : ℕ => ((n : ℝ) - r) ^ 2)
    (Filter.Eventually.of_forall fun n => sq_nonneg _) hi (a ^ 2)
  rw [integral_poisson_centered_sq] at hm
  have heq : {n : ℕ | a ^ 2 ≤ ((n : ℝ) - r) ^ 2} =
      {n : ℕ | a ≤ |(n : ℝ) - r|} := by
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      nlinarith [sq_abs ((n : ℝ) - r), abs_nonneg ((n : ℝ) - r)]
    · intro h
      nlinarith [sq_abs ((n : ℝ) - r), abs_nonneg ((n : ℝ) - r)]
  rw [heq] at hm
  exact (le_div_iff₀ (sq_pos_of_pos ha)).2 (by simpa [mul_comm] using hm)

/-- A Poisson count of mean `c * t`, divided by `t`, obeys a
Chebyshev bound uniform over the choice of probability space. -/
theorem poisson_normalized_deviation_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℕ) (c t ε : ℝ) (hc : 0 ≤ c) (ht : 0 < t)
    (hε : 0 < ε) (hN : Measurable N)
    (hlaw : P.map N = poissonMeasure ⟨c * t, mul_nonneg hc ht.le⟩) :
    P.real {ω | ε ≤ |(N ω : ℝ) / t - c|} ≤ c / (ε ^ 2 * t) := by
  let r : ℝ≥0 := ⟨c * t, mul_nonneg hc ht.le⟩
  have h := poisson_measure_deviation_le r (ε * t) (mul_pos hε ht)
  have hset : {ω | ε ≤ |(N ω : ℝ) / t - c|} =
      N ⁻¹' {n : ℕ | ε * t ≤ |(n : ℝ) - r|} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, r]
    rw [show (N ω : ℝ) / t - c = ((N ω : ℝ) - c * t) / t by field_simp,
      abs_div, abs_of_pos ht]
    change ε ≤ |(N ω : ℝ) - c * t| / t ↔ ε * t ≤ |(N ω : ℝ) - c * t|
    exact le_div_iff₀ ht
  rw [hset, measureReal_def, ← Measure.map_apply hN MeasurableSet.of_discrete, hlaw]
  change (poissonMeasure r).real _ ≤ _
  calc
    _ ≤ (r : ℝ) / (ε * t) ^ 2 := h
    _ = c / (ε ^ 2 * t) := by
      change c * t / (ε * t) ^ 2 = c / (ε ^ 2 * t)
      field_simp

/-- Poisson counts with mean proportional to time converge in measure to
the proportionality constant after division by time. -/
theorem poisson_normalized_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℝ → Ω → ℕ)
    (c : ℝ) (hc : 0 ≤ c) (hN : ∀ t, Measurable (N t))
    (hlaw : ∀ t (ht : 0 < t), P.map (N t) =
      poissonMeasure ⟨c * t, mul_nonneg hc ht.le⟩) :
    TendstoInMeasure P (fun t ω => (N t ω : ℝ) / t) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hden : Tendsto (fun t : ℝ => ε ^ 2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (sq_pos_of_pos hε)
  have hbound : Tendsto (fun t : ℝ => c / (ε ^ 2 * t)) atTop (𝓝 0) :=
    hden.const_div_atTop c
  apply squeeze_zero' (Filter.Eventually.of_forall fun t => measureReal_nonneg)
    ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs] using
    poisson_normalized_deviation_le P (N t) c t ε hc ht hε (hN t) (hlaw t ht)

end ParetoPeeling
