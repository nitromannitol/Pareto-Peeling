import ParetoPeeling.Steps.Sec3.PoissonCountFourthMoment
import ParetoPeeling.Infra.BorelCantelli

/-! # Almost-sure convergence of Poisson counts

Fourth-moment bounds give complete convergence for Poisson counts with
linearly growing means, even when the counts at different times are dependent.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- The normalized count has an inverse-square deviation bound for `t ≥ 1`. -/
theorem poisson_normalized_fourth_deviation_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : Ω → ℕ) (c t ε : ℝ) (hc : 0 ≤ c) (ht : 1 ≤ t)
    (hε : 0 < ε) (hN : Measurable N)
    (hlaw : P.map N = poissonMeasure ⟨c * t, mul_nonneg hc (by linarith)⟩) :
    P.real {ω | ε ≤ |(N ω : ℝ) / t - c|} ≤
      ((3 * c ^ 2 + c) / ε ^ 4) * (1 / t ^ 2) := by
  have ht0 : 0 < t := by linarith
  let r : ℝ≥0 := ⟨c * t, mul_nonneg hc ht0.le⟩
  have h := poisson_measure_deviation_fourth_le r (ε * t) (mul_pos hε ht0)
  have hset : {ω | ε ≤ |(N ω : ℝ) / t - c|} =
      N ⁻¹' {n : ℕ | ε * t ≤ |(n : ℝ) - r|} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, r]
    rw [show (N ω : ℝ) / t - c = ((N ω : ℝ) - c * t) / t by field_simp,
      abs_div, abs_of_pos ht0]
    change ε ≤ |(N ω : ℝ) - c * t| / t ↔ ε * t ≤ |(N ω : ℝ) - c * t|
    exact le_div_iff₀ ht0
  rw [hset, measureReal_def, ← Measure.map_apply hN MeasurableSet.of_discrete, hlaw]
  change (poissonMeasure r).real _ ≤ _
  calc
    _ ≤ (3 * (r : ℝ) ^ 2 + r) / (ε * t) ^ 4 := h
    _ ≤ ((3 * c ^ 2 + c) / ε ^ 4) * (1 / t ^ 2) := by
      change (3 * (c * t) ^ 2 + c * t) / (ε * t) ^ 4 ≤ _
      have hct : c * t ≤ c * t ^ 2 := by nlinarith [mul_nonneg hc (sq_nonneg (t - 1))]
      have heps : 0 < ε ^ 4 := pow_pos hε 4
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
      rw [div_le_iff₀ (pow_pos (mul_pos hε ht0) 4)]
      field_simp
      nlinarith

/-- Poisson counts with mean `c(n+1)` converge completely to `c` when
normalized by `n+1`; no independence between different counts is required. -/
theorem poisson_normalized_complete {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → Ω → ℕ)
    (c : ℝ) (hc : 0 ≤ c) (hN : ∀ n, Measurable (N n))
    (hlaw : ∀ n, P.map (N n) =
      poissonMeasure ⟨c * ((n : ℝ) + 1), mul_nonneg hc (by positivity)⟩) :
    CompletelyConvergesTo P (fun n ω => (N n ω : ℝ) / ((n : ℝ) + 1)) c := by
  intro ε hε
  let C := (3 * c ^ 2 + c) / ε ^ 4
  have hs : Summable (fun n : ℕ => C * (1 / ((n : ℝ) + 1) ^ 2)) := by
    refine Summable.mul_left _ ?_
    exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two) |>.congr
      fun n => by push_cast; ring
  apply ne_top_of_le_ne_top (lt_top_iff_ne_top.mp hs.tsum_ofReal_lt_top)
  apply ENNReal.tsum_le_tsum
  intro n
  let E := {ω | ε < |(N n ω : ℝ) / ((n : ℝ) + 1) - c|}
  let F := {ω | ε ≤ |(N n ω : ℝ) / ((n : ℝ) + 1) - c|}
  have hEF : E ⊆ F := by
    intro ω hω
    change ε < |(N n ω : ℝ) / ((n : ℝ) + 1) - c| at hω
    change ε ≤ |(N n ω : ℝ) / ((n : ℝ) + 1) - c|
    exact le_of_lt hω
  have hbound := poisson_normalized_fourth_deviation_le P (N n) c ((n : ℝ) + 1) ε
    hc (by linarith [Nat.cast_nonneg (α := ℝ) n]) hε (hN n) (hlaw n)
  have hreal : P.real E ≤ C * (1 / ((n : ℝ) + 1) ^ 2) :=
    (measureReal_mono hEF (measure_ne_top P _)).trans hbound
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Poisson counts with linearly growing means converge almost surely to
their rate, without an independence assumption across times. -/
theorem poisson_normalized_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → Ω → ℕ)
    (c : ℝ) (hc : 0 ≤ c) (hN : ∀ n, Measurable (N n))
    (hlaw : ∀ n, P.map (N n) =
      poissonMeasure ⟨c * ((n : ℝ) + 1), mul_nonneg hc (by positivity)⟩) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (N n ω : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 c) :=
  (poisson_normalized_complete P N c hc hN hlaw).ae_tendsto

end ParetoPeeling
