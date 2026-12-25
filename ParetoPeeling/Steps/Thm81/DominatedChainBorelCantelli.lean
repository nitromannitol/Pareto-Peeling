import ParetoPeeling.Steps.Thm81.DominatedTranslatedChain
import ParetoPeeling.Steps.Thm81.RectangleChainHeight

/-! Almost-sure chain bounds under dominated Poisson intensities. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Geometric tails exclude long rectangle chains eventually, for any
sequence of homogeneously dominated Poisson intensities. -/
theorem poisson_ae_eventually_dominated_rectangle_chainHeight_lt {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (μ : ℕ → Measure (Space d))
    (ρ : ℕ → ℝ) (r : ℕ → ℕ) (a q : Space d) (hq : ∀ j, 0 ≤ q j)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (μ n) ∧
      0 ≤ ρ n ∧ μ n ≤ ENNReal.ofReal (ρ n) • volume)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ c * (n : ℝ) ^ α ≤ (r n : ℝ))
    (hintensity : ∀ᶠ n in atTop,
      (ρ n * ∏ j, q j) * (Real.exp 1 / (r n : ℝ)) ^ d ≤ Real.exp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' (Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (r n : ℕ∞) := by
  let A : ℕ → Set Ω := fun n => {ω | ∃ x : Fin (r n) → Space d,
    Function.Injective x ∧
    (∀ i, x i ∈ Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)}) ∧
    (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)}
  have htail : ∀ᶠ n in atTop, P (A n) ≤
      ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ α)) := by
    filter_upwards [hY, hr, hintensity] with n hn hrn hin
    have hv : 0 ≤ ρ n * ∏ j, q j :=
      mul_nonneg hn.2.1 (Finset.prod_nonneg fun j _ => hq j)
    have ht := (poisson_dominated_translated_rectangle_chain_le hd (ρ n) hn.2.1
      hn.1 hn.2.2 a q hq).trans (factorial_chain_tail_le_geometric hv hrn.1 hin)
    have hreal : P.real (A n) ≤ Real.exp (-c * (n : ℝ) ^ α) := by
      calc
        P.real (A n) ≤ Real.exp (-1) ^ r n := ht
        _ = Real.exp (-(r n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-c * (n : ℝ) ^ α) := Real.exp_le_exp.mpr (by linarith [hrn.2])
    rw [← ofReal_measureReal (measure_ne_top P (A n))]
    exact ENNReal.ofReal_le_ofReal hreal
  filter_upwards [ae_eventually_notMem_of_eventual_stretched_exponential_bound P A hc hα htail]
    with ω hω
  filter_upwards [hω] with n hn
  by_contra hnot
  exact hn (exists_coordinate_chain_of_le_chainHeight _ (le_of_not_gt hnot))

end ParetoPeeling.HigherDim
