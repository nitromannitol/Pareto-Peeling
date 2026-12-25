import ParetoPeeling.Steps.Thm81.GeometricChainBorelCantelli
import ParetoPeeling.Steps.Thm81.StrictChains

/-! Chain-height consequences of the rectangle tail estimate. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A coordinatewise chain in Euclidean space can be enumerated whenever
its image under `WithLp.ofLp` has the stated chain height. -/
theorem exists_coordinate_chain_of_le_chainHeight {d r : ℕ} (A : Set (Space d))
    (h : (r : ℕ∞) ≤ (WithLp.ofLp '' A).chainHeight (· ≤ ·)) :
    ∃ x : Fin r → Space d, Function.Injective x ∧ (∀ i, x i ∈ A) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k) := by
  obtain ⟨x, hx, hs⟩ := exists_strictMono_of_le_chainHeight (WithLp.ofLp '' A) r h
  refine ⟨fun i => WithLp.toLp 2 (x i), ?_, ?_, ?_⟩
  · exact (WithLp.toLp_injective 2).comp hs.injective
  · intro i
    obtain ⟨y, hy, hxy⟩ := hx i
    change WithLp.toLp 2 (x i) ∈ A
    rw [← hxy]
    simpa using hy
  · intro i j hij k
    exact hs.monotone hij k

/-- Almost-sure eventual absence of long chains bounds the chain height
of the part of the cloud in the rectangle. -/
theorem poisson_ae_eventually_translated_rectangle_chainHeight_lt {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (N r : ℕ → ℕ)
    (a q : Space d) (hq : ∀ j, 0 ≤ q j) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U (N n)))
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ c * (n : ℝ) ^ α ≤ (r n : ℝ))
    (hintensity : ∀ᶠ n in atTop,
      ((N n : ℝ) * ∏ j, q j) * (Real.exp 1 / (r n : ℝ)) ^ d ≤ Real.exp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' (Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (r n : ℕ∞) := by
  filter_upwards [poisson_ae_eventually_no_translated_rectangle_chain hd Y U N r a q hq
    hc hα hY hr hintensity] with ω hω
  filter_upwards [hω] with n hn
  by_contra hnot
  exact hn (exists_coordinate_chain_of_le_chainHeight _ (le_of_not_gt hnot))

end ParetoPeeling.HigherDim
