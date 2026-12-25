import ParetoPeeling.Defs.Poisson

/-! # Existence of Poisson point processes (statement)

The paper takes the Poisson processes `X_{nf}` of intensity `nf` in `U` for granted ("[Kingman]"). `PoissonExistenceInput` states Kingman's existence theorem for the finite non-atomic mean
measures that occur (`poissonIntensity U (nf)` with `U` and `f` bounded). It is proved, not assumed:
`poissonExistence` in `ParetoPeeling/Proofs/Sec1/Realization.lean`.
-/

open MeasureTheory ProbabilityTheory

namespace ParetoPeeling

/-- **Kingman's existence theorem** for Poisson processes (J. F. C. Kingman, *Poisson processes*, Oxford Studies in
Probability 3, 1993, Section 2.5, "Existence Theorem": a non-atomic measure `μ = Σ μ_n` with `μ_n(S) < ∞` is the
mean measure of a Poisson process on `S`), here for a finite non-atomic measure `μ` on `ℝ²` and with Kingman's Poisson
process given by its counts (`IsPoissonPointProcess`). The paper takes the processes `X_{nf}` for granted ("[Kingman]"). Proved as `poissonExistence` (ParetoPeeling/Proofs/Sec1/Realization.lean), so it is not a literature
input. -/
def PoissonExistenceInput : Prop :=
  ∀ (μ : Measure Plane), IsFiniteMeasure μ → (∀ x : Plane, μ {x} = 0) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : Ω → Set Plane),
      IsPoissonPointProcess P X μ

end ParetoPeeling
