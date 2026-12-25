import ParetoPeeling.Statements.Thm81Replacement

/-! # Uniform-in-base chain bounds for moving cone intervals (named input)

`Thm81MovingIntervalBounds` is the probabilistic input shared by the lower viscosity test
(`Thm81LowerViscosityAE`, the lower viscosity lemma) and the cone-gap upper test
(`Thm81ConeGapAE`, the cone-gap lemma). For a Poisson family of intensities `n U` on a bounded
open set `U`, the normalized longest chain of `X n` in the cone interval `y + [0, q]_K`, with
`y` in a small ball about `x`, converges uniformly to `g_K(q)`, almost surely.
The translated interval is written as `{w | w - y ∈ coneInterval K q}`. The containment in `U`
is required, since the intensity vanishes outside `U`. -/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParetoPeeling.HigherDim

universe v

/-- **Named input: uniform-in-base chain bounds for moving cone intervals.** Let `U` be bounded
and open, and `X n` Poisson of intensity `n U` (any coupling). Let `K = linfCone ks` and
`q ∈ int K` with the interval `x + [0, q]_K` inside `U`. Then there is a radius `ρ > 0` such that
the translates `y + [0, q]_K`, `dist y x < ρ`, lie in `U`, and almost surely, eventually in `n`,
every such translate has normalized longest chain within `ε` of `g_K(q)`. -/
def Thm81MovingIntervalBounds : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ ks : Fin d × Bool, ∀ q ∈ interior (linfCone ks.1 ks.2), ∀ x : Space d,
        (∀ z ∈ coneInterval (linfCone ks.1 ks.2) q, x + z ∈ U) →
        ∀ ε : ℝ, 0 < ε →
          ∃ ρ : ℝ, 0 < ρ ∧
            (∀ y : Space d, dist y x < ρ → ∀ z ∈ coneInterval (linfCone ks.1 ks.2) q, y + z ∈ U) ∧
            ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ y : Space d, dist y x < ρ →
              |(n : ℝ) ^ (-(1 / (d : ℝ))) *
                ((coneLongestChain (linfCone ks.1 ks.2)
                  (X n ω ∩ {w | w - y ∈ coneInterval (linfCone ks.1 ks.2) q})).toNat : ℝ) -
                  g ks q| ≤ ε

end ParetoPeeling.HigherDim
