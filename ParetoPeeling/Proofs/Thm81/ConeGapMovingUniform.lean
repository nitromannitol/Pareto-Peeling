import ParetoPeeling.Statements.Thm81Replacement

/-! # Theorem 8.1: the universal upper moving-interval bound (named input of `Thm81ConeGapAE`)

This file states the Prop. `Thm81MovingIntervalBounds` in
`Steps/Thm81/MovingIntervalBounds.lean` is pointwise in `(ks, q, x, ε)` and therefore does not
give one almost-sure event for all test functions. The upper bound needs no containment of the
translated interval in `U`.

For a Poisson family `X n` of intensity `n U` (any coupling), almost surely: for every signed cone
`K = linfCone ks`, every `q ∈ int K`, every point `x`, and every `ε > 0`, there is `ρ > 0` such that
eventually in `n`, every translate `y + [0, q]_K` with `dist y x < ρ` has normalized longest chain at
most `g_K(q) + ε`. -/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

universe v

/-- **Named input: universal upper bound for moving cone intervals.** -/
def Thm81MovingIntervalUpperAE : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ᵐ ω ∂P, ∀ ks : Fin d × Bool, ∀ q ∈ interior (linfCone ks.1 ks.2), ∀ x : Space d,
        ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ y : Space d, dist y x < ρ →
          (n : ℝ) ^ (-(1 / (d : ℝ))) *
            ((coneLongestChain (linfCone ks.1 ks.2)
              (X n ω ∩ {w | w - y ∈ coneInterval (linfCone ks.1 ks.2) q})).toNat : ℝ) ≤
              g ks q + ε

end ParetoPeeling.HigherDim
