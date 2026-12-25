import ParetoPeeling.Statements.Thm81Replacement
import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed

/-! # Named input (A0): the zero-gradient case of the lower viscosity test

`Thm81LowerZeroGradientAE` is the case `p = 0` of the lower viscosity inequality for the lower
half-relaxed limit (the lower viscosity lemma). It is an almost-sure statement about
the same random heights as `Thm81LowerViscosityAE`, with the same hypotheses on `d`, `U`, and the
Poisson clouds. It is proved in the files `Proofs/Thm81/LowerViscosityZero*.lean` as
`thm81LowerZeroGradientAE_holds`. -/

open MeasureTheory ProbabilityTheory Filter Set

namespace ParetoPeeling.HigherDim

universe v

/-- **Input (A0): zero gradient is impossible for a lower test at a positive point.** Almost
surely, for every `x0 ∈ U` at which the lower half-relaxed limit is positive, and every function
`ψ` that is differentiable at `x0` and touches the limit from below at `x0`, the gradient of `ψ`
at `x0` is nonzero. -/
def Thm81LowerZeroGradientAE : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
    IsParetoEfficient linfNorm U →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ᵐ ω ∂P, ∀ x0 ∈ U, ∀ ψ : Space d → ℝ,
        0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0 →
        DifferentiableAt ℝ ψ x0 →
        (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r,
          ψ y ≤ (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal) →
        ψ x0 = (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal →
        gradient ψ x0 ≠ 0

end ParetoPeeling.HigherDim
