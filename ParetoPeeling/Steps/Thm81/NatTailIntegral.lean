import ParetoPeeling.Steps.Thm81.ScaledConeTail

/-! Tail-sum identities for nonnegative integer-valued random variables. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A natural number is the sum of the indicators of its strict upper tails. -/
theorem natCast_eq_tsum_tail_indicators (n : ℕ) :
    (n : ℝ≥0∞) = ∑' j : ℕ, if j < n then 1 else 0 := by
  classical
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj => by simp only [Finset.mem_range] at hj; simp [hj])]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [Finset.filter_true_of_mem (fun j hj => Finset.mem_range.mp hj), Finset.card_range]

/-- The lower integral of a natural-valued random variable is the sum of its
strict upper-tail measures. -/
theorem lintegral_natCast_eq_tsum_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → ℕ} (hN : AEMeasurable N P) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂P = ∑' j : ℕ, P {ω | j < N ω} := by
  classical
  have hset (j : ℕ) : NullMeasurableSet {ω | j < N ω} P :=
    hN.nullMeasurableSet_preimage (measurableSet_Ioi : MeasurableSet (Ioi j))
  have hpoint (ω : Ω) : (N ω : ℝ≥0∞) =
      ∑' j : ℕ, {ω | j < N ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    rw [natCast_eq_tsum_tail_indicators]
    apply tsum_congr
    intro j
    by_cases h : j < N ω <;> simp [h]
  rw [lintegral_congr hpoint, lintegral_tsum]
  · exact tsum_congr (fun j => lintegral_indicator_one₀ (hset j))
  · intro j
    exact aemeasurable_const.indicator₀ (hset j)

end ParetoPeeling.HigherDim
