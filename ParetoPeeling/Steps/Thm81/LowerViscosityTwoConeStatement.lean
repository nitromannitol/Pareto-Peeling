import ParetoPeeling.Statements.Thm81Replacement
import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed

/-! # Named input (A2): the two-active-cone case of the lower viscosity test

`Thm81LowerTwoConeAE` is the case of two distinct signed cones active at the gradient of a smooth
lower test of the lower half-relaxed limit (the lower viscosity lemma, the case of
two active cones). The conclusion is that the gradient then vanishes. Together with the
zero-gradient input `Thm81LowerZeroGradientAE` this excludes the configuration. It is an
almost-sure statement about the same random heights as `Thm81LowerViscosityAE`, with the same
hypotheses, including the smooth-test hypothesis `IsSmoothTestFunctionAt`. It is proved in
`Proofs/Thm81/LowerViscosityTwoCone*.lean` as `thm81LowerTwoConeAE_holds`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

universe v

/-- **Input (A2): two active signed cones force a zero gradient.** Almost surely, for every
`x0 ∈ U` where the lower half-relaxed limit is positive, every smooth test `ψ` (in the sense of
`IsSmoothTestFunctionAt`) that touches the limit from below at `x0` satisfies: if two distinct
signed cones `ks ≠ ks'` are both active at the gradient, then the gradient is zero. -/
def Thm81LowerTwoConeAE : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
    IsParetoEfficient linfNorm U →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ᵐ ω ∂P, ∀ x0 ∈ U, ∀ ψ : Space d → ℝ,
        0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0 →
        IsSmoothTestFunctionAt ψ x0 →
        (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r,
          ψ y ≤ (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal) →
        ψ x0 = (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal →
        ∀ ks ks' : Fin d × Bool, ks ≠ ks' →
          (∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0) →
          (∀ q ∈ linfCone ks'.1 ks'.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0) →
          gradient ψ x0 = 0

end ParetoPeeling.HigherDim
