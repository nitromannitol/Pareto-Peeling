import ParetoPeeling.Steps.Sec3.HammersleyPartitionFamily
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Lower mean bounds from almost-sure bounds

A nonnegative integrable sequence that is eventually above a positive
constant almost surely has asymptotic mean at least that constant.
-/

open MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Almost-sure eventual lower bounds transfer to eventual lower bounds on
means for nonnegative integrable random variables. -/
theorem eventually_lt_integral_of_ae_eventually_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : ℕ → Ω → ℝ) (a b : ℝ) (ha : 0 < a) (hba : b < a)
    (hG : ∀ n, Integrable (G n) P) (hG0 : ∀ n ω, 0 ≤ G n ω)
    (hbound : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, a ≤ G n ω) :
    ∀ᶠ n : ℕ in atTop, b < ∫ ω, G n ω ∂P := by
  let F (n : ℕ) (ω : Ω) := min a (G n ω)
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) P := by
    exact (aemeasurable_const.min (hG n).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ ω ∂P, ‖F n ω‖ ≤ a := by
    filter_upwards [] with ω
    have h0 : 0 ≤ F n ω := le_min ha.le (hG0 n ω)
    have hle : F n ω ≤ a := min_le_left _ _
    rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 a) := by
    filter_upwards [hbound] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    exact (min_eq_left hn).symm
  have hint : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 a) := by
    have h := tendsto_integral_of_dominated_convergence (fun _ => a) hmeas (integrable_const a) hdom hlim
    simpa using h
  have hFintegrable (n : ℕ) : Integrable (F n) P :=
    (integrable_const a).mono' (hmeas n) (hdom n)
  have hmono (n : ℕ) : (∫ ω, F n ω ∂P) ≤ ∫ ω, G n ω ∂P :=
    integral_mono_ae (hFintegrable n) (hG n) (Filter.Eventually.of_forall fun ω => min_le_right _ _)
  filter_upwards [(tendsto_order.1 hint).1 b hba] with n hn
  exact hn.trans_le (hmono n)

/-- The mean square-chain count is asymptotically at least the total
stationary intensity of any finite subcharacteristic partition. -/
theorem IsPoissonPointProcess.eventually_partition_lower_mean_integer
    {Ω : Type} {ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {Z : Ω → Set Plane} (hZ : IsPoissonPointProcess P Z volume)
    (γ l u : ι → ℝ) (hγ : ∀ i, 0 < γ i) (hl : ∀ i, 0 ≤ l i)
    (hlu : ∀ i, l i ≤ u i) (hu : ∀ i, u i ≤ 1)
    (hchar : ∀ i, u i < 1 / (γ i * γ i))
    (hsep : ∀ i j, i ≠ j → u i ≤ l j ∨ u j ≤ l i)
    (hpositive : 0 < ∑ i, γ i * (u i - l i))
    (b : ℝ) (hb : b < ∑ i, γ i * (u i - l i)) :
    ∀ᶠ n : ℕ in atTop, b <
      (∫ ω, (hammersleyPoissonCount (Z ω) ((n : ℝ) + 1) ((n : ℝ) + 1) : ℝ) ∂P) /
        ((n : ℝ) + 1) := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  obtain ⟨N, _, hlim, hle⟩ := hZ.exists_stationary_partition_family γ l u hγ hl hlu hu hchar hsep
  let c : ℝ := ∑ i, γ i * (u i - l i)
  let a : ℝ := (max b 0 + c) / 2
  have hbc : b < c := hb
  have hc : 0 < c := hpositive
  have hmax : max b 0 < c := max_lt hbc hc
  have ha : 0 < a := by dsimp [a]; have := le_max_right b (0 : ℝ); linarith
  have hba : b < a := by dsimp [a]; have := le_max_left b (0 : ℝ); linarith
  have hac : a < c := by dsimp [a]; linarith
  let G (n : ℕ) (ω : Ω) :=
    (hammersleyPoissonCount (Z ω) ((n : ℝ) + 1) ((n : ℝ) + 1) : ℝ) / ((n : ℝ) + 1)
  have hG (n : ℕ) : Integrable (G n) P :=
    (poisson_hammersleyCount_integrable P Z hZ _ _).2.div_const _
  have hG0 (n : ℕ) (ω : Ω) : 0 ≤ G n ω := by dsimp [G]; positivity
  have hbound : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, a ≤ G n ω := by
    filter_upwards [hlim, hle] with ω hlimω hleω
    have habove := (tendsto_order.1 hlimω).1 a hac
    filter_upwards [habove, hleω] with n hn hle'
    have hT : 0 ≤ (n : ℝ) + 1 := by positivity
    have hcast : (∑ i, (N i n ω : ℝ)) ≤
        (hammersleyPoissonCount (Z ω) ((n : ℝ) + 1) ((n : ℝ) + 1) : ℝ) := by
      exact_mod_cast hle'
    have hdiv := div_le_div_of_nonneg_right hcast hT
    rw [Finset.sum_div] at hdiv
    exact (le_of_lt hn).trans hdiv
  have h := eventually_lt_integral_of_ae_eventually_ge P G a b ha hba hG hG0 hbound
  filter_upwards [h] with n hn
  simpa only [G, integral_div] using hn

end ParetoPeeling
