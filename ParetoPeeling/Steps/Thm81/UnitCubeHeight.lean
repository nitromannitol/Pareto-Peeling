import ParetoPeeling.Steps.Thm81.HomogeneousGrid
import ParetoPeeling.Steps.Thm81.StrictChains

/-! The factorial upper tail for coordinatewise chain height. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The factorial chain-event bound also bounds the chain height of the
coordinate representation of a homogeneous Poisson cloud in the unit cube. -/
theorem poisson_homogeneous_unitCube_height_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X (ENNReal.ofReal ρ • volume)) :
    P.real {ω | (r : ℕ∞) ≤ (WithLp.ofLp '' (X ω ∩ unitGridCube d)).chainHeight (· ≤ ·)} ≤
      ρ ^ r / (r.factorial : ℝ) ^ d := by
  have hsub : {ω | (r : ℕ∞) ≤ (WithLp.ofLp '' (X ω ∩ unitGridCube d)).chainHeight (· ≤ ·)} ⊆
      {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
        (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
        (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} := by
    intro ω hω
    obtain ⟨y, hy, hmono⟩ := exists_strictMono_of_le_chainHeight _ r hω
    refine ⟨fun i => WithLp.toLp 2 (y i), ?_, ?_, ?_⟩
    · intro i j hij
      apply hmono.injective
      exact congrArg WithLp.ofLp hij
    · intro i
      obtain ⟨z, hz, heq⟩ := hy i
      simpa [← heq] using hz
    · intro i j hij k
      exact (hmono.monotone hij) k
  exact (measureReal_mono hsub).trans (poisson_homogeneous_unitCube_chain_le hd ρ hρ hX)

end ParetoPeeling.HigherDim
