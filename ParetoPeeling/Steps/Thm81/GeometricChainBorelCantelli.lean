import ParetoPeeling.Steps.Thm81.FactorialChainTail
import ParetoPeeling.Steps.Thm81.StretchedExponential

/-! Almost-sure exclusion of long Poisson chains. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A geometric chain estimate gives an almost-sure eventual exclusion of
chains of power-law length, without independence between sample indices. -/
theorem poisson_ae_eventually_no_translated_rectangle_chain {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (N r : ℕ → ℕ)
    (a q : Space d) (hq : ∀ j, 0 ≤ q j) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U (N n)))
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ c * (n : ℝ) ^ α ≤ (r n : ℝ))
    (hintensity : ∀ᶠ n in atTop,
      ((N n : ℝ) * ∏ j, q j) * (Real.exp 1 / (r n : ℝ)) ^ d ≤ Real.exp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ¬ ∃ x : Fin (r n) → Space d,
      Function.Injective x ∧
      (∀ i, x i ∈ Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k) := by
  let A : ℕ → Set Ω := fun n => {ω | ∃ x : Fin (r n) → Space d,
    Function.Injective x ∧
    (∀ i, x i ∈ Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)}) ∧
    (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)}
  have htail : ∀ᶠ n in atTop, P (A n) ≤
      ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ α)) := by
    filter_upwards [hY, hr, hintensity] with n hn hrn hin
    have ht := poisson_restricted_translated_rectangle_chain_le_geometric hd hrn.1 hn a q hq
      (Real.exp (-1)) hin
    have hreal : P.real (A n) ≤ Real.exp (-c * (n : ℝ) ^ α) := by
      calc
        P.real (A n) ≤ Real.exp (-1) ^ r n := ht
        _ = Real.exp (-(r n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-c * (n : ℝ) ^ α) := Real.exp_le_exp.mpr (by linarith [hrn.2])
    rw [← ofReal_measureReal (measure_ne_top P (A n))]
    exact ENNReal.ofReal_le_ofReal hreal
  exact ae_eventually_notMem_of_eventual_stretched_exponential_bound P A hc hα htail

end ParetoPeeling.HigherDim
