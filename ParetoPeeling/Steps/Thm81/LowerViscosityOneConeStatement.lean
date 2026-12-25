import ParetoPeeling.Statements.Thm81Replacement
import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed

/-! # Named input (A1): the one-active-cone case of the lower viscosity test

`Thm81LowerOneConeAE` is the case of exactly one active signed cone at the gradient of a smooth
lower test of the lower half-relaxed limit (the lower viscosity lemma, the case
of exactly one active cone `K`). Its conclusion is the Hamiltonian inequality
`1 ≤ H_d(∇ψ)` at the contact point, which is the viscosity inequality for this configuration.
It is an almost-sure statement about the same random heights as `Thm81LowerViscosityAE`, with the
same hypotheses on `d`, `g`, `U`, and the Poisson clouds. It is proved in
`Proofs/Thm81/LowerViscosityOneCone*.lean` as `thm81LowerOneConeAE_of_moving`, from the named
input `Thm81MovingIntervalBounds` (hypothesis). -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

universe v

/-- **Input (A1): one active signed cone gives the Hamiltonian inequality.** Almost surely, for
every `x0 ∈ U` at which the lower half-relaxed limit is positive, every smooth function `ψ` that
touches the limit from below at `x0` (`ψ x0` equal to the limit) satisfies: if exactly one signed
cone is active at the gradient `∇ψ(x0)` (active means `⟪∇ψ(x0), q⟫ ≤ 0` on the cone, and no other
signed cone is active), then `1 ≤ chainHamiltonian g (∇ψ(x0))`. -/
def Thm81LowerOneConeAE : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U →
    IsParetoEfficient linfNorm U →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ᵐ ω ∂P, ∀ x0 ∈ U, ∀ ψ : Space d → ℝ, IsSmoothTestFunctionAt ψ x0 →
        0 < lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0 →
        (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r,
          ψ y ≤ (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) y).toReal) →
        ψ x0 = (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x0).toReal →
        (∃ ks : Fin d × Bool, (∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0) ∧
          ∀ ks' : Fin d × Bool, ks' ≠ ks →
            ¬ ∀ q ∈ linfCone ks'.1 ks'.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0) →
        1 ≤ chainHamiltonian g (gradient ψ x0)

end ParetoPeeling.HigherDim
