import ParetoPeeling.Steps.Thm81.MovingIntervalBounds

/-! # Theorem 8.1: the contained part of the universal upper moving-interval bound

From the pointwise moving-interval bounds `Thm81MovingIntervalBounds` (taken as a hypothesis), the
upper bound `n^{-1/d} ℓ_K(X n ∩ (a + [0,q]_K)) ≤ g_K(q) + ε` holds almost surely, eventually in `n`,
at every base `a` with `a + [0,q]_K ⊆ U`: it is the value at the base point of the radius-`ρ` bound.
The bases with `a + [0,q]_K ⊄ U` are not covered by `Thm81MovingIntervalBounds`; they are treated in
`ConeGapUpperUncontained.lean`. -/

open MeasureTheory ProbabilityTheory Filter Set

universe v

namespace ParetoPeeling.HigherDim

/-- The upper per-base bound at a base whose cone interval lies in `U`, from the pointwise
moving-interval bounds. -/
theorem coneGapUpper_contained_of_bounds (hB : Thm81MovingIntervalBounds.{v})
    {d : ℕ} (hd : 2 ≤ d) (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    (U : Set (Space d)) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    (ks : Fin d × Bool) (q : Space d) (hq : q ∈ interior (linfCone ks.1 ks.2))
    (a : Space d) (hcont : ∀ z ∈ coneInterval (linfCone ks.1 ks.2) q, a + z ∈ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / (d : ℝ))) *
        ((coneLongestChain (linfCone ks.1 ks.2)
          (X n ω ∩ {w | w - a ∈ coneInterval (linfCone ks.1 ks.2) q})).toNat : ℝ) ≤
        g ks q + ε := by
  obtain ⟨ρ, hρ, -, hae⟩ := hB d hd g hg U hU hUb Ω P X hX ks q hq a hcont ε hε
  filter_upwards [hae] with ω hω
  refine hω.mono fun n hn => ?_
  have h := abs_le.mp (hn a (by rw [dist_self]; exact hρ))
  linarith [h.2]

end ParetoPeeling.HigherDim
