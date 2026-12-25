import ParetoPeeling.Steps.Thm81.ExponentialBorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Summability of stretched exponential exceptional probabilities. -/

open Filter MeasureTheory Asymptotics
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Exponential decay in a positive power of the index is summable. -/
theorem summable_exp_neg_mul_nat_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ α)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have ho := (isLittleO_exp_neg_mul_rpow_atTop hc (-2 / α)).comp_tendsto ht
  have ho' : (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ α)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    apply ho.isBigO.congr' (EventuallyEq.rfl) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    field_simp [hα.ne']
  exact summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num)) ho'

/-- Borel–Cantelli for events with stretched exponential bounds. -/
theorem ae_eventually_notMem_of_stretched_exponential_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hbound : ∀ n, P (A n) ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ α))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  apply MeasureTheory.ae_eventually_notMem
  apply ne_top_of_le_ne_top (lt_top_iff_ne_top.mp (summable_exp_neg_mul_nat_rpow hc hα).tsum_ofReal_lt_top)
  exact ENNReal.tsum_le_tsum hbound

/-- The stretched exponential bound may hold only for sufficiently large indices. -/
theorem ae_eventually_notMem_of_eventual_stretched_exponential_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hbound : ∀ᶠ n in atTop, P (A n) ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ α))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  let B : ℕ → Set Ω := fun n => if N ≤ n then A n else ∅
  have hB : ∀ n, P (B n) ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ α)) := by
    intro n
    by_cases hn : N ≤ n
    · simpa [B, hn] using hN n hn
    · simp [B, hn]
  filter_upwards [ae_eventually_notMem_of_stretched_exponential_bound P B hc hα hB] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with n hn hNn
  simpa [B, hNn] using hn

end ParetoPeeling.HigherDim
