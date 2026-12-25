import ParetoPeeling.Steps.Sec1.Cor13

/-! # Corollary 1.3 from the conclusion of Theorem 1.1, data-pointwise

`cor13Corrected` (`ParetoPeeling.Proofs.Sec1.LevelSet`) derives the corrected candidate
`Cor13LevelSetCorrectedCandidateStmt` from `Thm11ParetoConvergenceStmt`, which is refuted as printed (`thm11_false`). The proof
of Corollary 1.3 only uses the conclusion of Theorem 1.1 for the
data `(φ, U, f)` at hand. This file states that conclusion and the corrected conclusion of Corollary 1.3 for fixed
data, so that the corollary transfers to every data class on which Theorem 1.1 is proved.

* `Thm11ConclusionWith φ U f ū`: `ū` is the viscosity solution of the Dirichlet problem eq. `eq:eikonal`, unique on
  `Ū`, and the a.s. uniform limit in `Ū` of the rescaled heights; `Thm11ConclusionFor φ U f := ∃ ū, ...`.
* `Cor13CorrectedWith φ U f ū`: the conclusion of `Cor13LevelSetCorrectedCandidateStmt` for the function `ū`;
  `Cor13CorrectedFor φ U f := ∃ ū, ...`.
* `thm11ParetoConvergenceStmt_iff`, `cor13LevelSetCorrectedCandidateStmt_iff`: the printed statements are the
  universal closures of these conclusions over the hypotheses of Theorem 1.1 (definitional check).
* `cor13CorrectedWith_of_conclusionWith_of_steps`: the reduction `cor13Corrected_of_steps`, run for fixed data.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- **Conclusion of Theorem 1.1 for fixed data, with the limit named** (`theorem:pareto-convergence`):
`ū` is a viscosity solution of the Dirichlet problem
`H̄_φ(Dū) = f` in `U`, `ū = 0` on `∂U`; every viscosity solution of this Dirichlet problem agrees with `ū` on `Ū`; and
for every family of Poisson processes `X_{nf}` of intensity `nf` in `U` (arbitrary coupling across `n`), a.s.
`ū_n = n^{-1/2} u_{X_{nf}} → ū` uniformly in `Ū`. This is the body of `Thm11ParetoConvergenceStmt` after its
hypotheses and its existential quantifier. -/
def Thm11ConclusionWith (φ : PlanarNorm) (U : Set Plane) (f ū : Plane → ℝ) : Prop :=
  IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
    (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U u → EqOn u ū (closure U)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

/-- **Conclusion of Theorem 1.1 for fixed data** `(φ, U, f)`: the body of `Thm11ParetoConvergenceStmt` after its
hypotheses. -/
def Thm11ConclusionFor (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ ū : Plane → ℝ, Thm11ConclusionWith.{u} φ U f ū

/-- **Corrected conclusion of Corollary 1.3 for fixed data, with the function named** (`cor:level-set`):
`ū` is a viscosity solution of the Dirichlet
problem eq. `eq:eikonal`; `v(x, t) = ū(x) - t` is a viscosity solution of the level-set equation eq. `eq:level-set`;
`E_0 = U`; the zero level sets of `v` have empty interior (no fattening); and a.s., for all levels `t > 0` with
`closure E_t = {x ∈ Ū | ū(x) ≥ t}`, `closure E^{(n)}_{⌊√n t⌋} → closure E_t` in the Hausdorff metric. This is the body
of `Cor13LevelSetCorrectedCandidateStmt` after its hypotheses and its existential quantifier. -/
def Cor13CorrectedWith (φ : PlanarNorm) (U : Set Plane) (f ū : Plane → ℝ) : Prop :=
  IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
    IsLevelSetViscositySolution φ.effHamiltonian f U (levelSetFunction ū) ∧
    geometricFlow U ū 0 = U ∧
    (∀ t : ℝ, 0 ≤ t → interior {x ∈ U | levelSetFunction ū (x, t) = 0} = ∅) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
        closure (geometricFlow U ū t) = {x ∈ closure U | t ≤ ū x} →
        TendstoHausdorff (fun n => closure (peel φ (X n ω) ⌊Real.sqrt n * t⌋₊))
          (closure (geometricFlow U ū t))

/-- **Corrected conclusion of Corollary 1.3 for fixed data** `(φ, U, f)`: the body of
`Cor13LevelSetCorrectedCandidateStmt` after its hypotheses. -/
def Cor13CorrectedFor (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ ū : Plane → ℝ, Cor13CorrectedWith.{u} φ U f ū

/-- Theorem 1.1 as printed is the universal closure of `Thm11ConclusionFor` over its hypotheses. -/
theorem thm11ParetoConvergenceStmt_iff :
    Thm11ParetoConvergenceStmt.{u} ↔
      ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
        Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
        Thm11ConclusionFor.{u} φ U f :=
  Iff.rfl

/-- The corrected candidate of Corollary 1.3 is the universal closure of `Cor13CorrectedFor` over the hypotheses of
Theorem 1.1. -/
theorem cor13LevelSetCorrectedCandidateStmt_iff :
    Cor13LevelSetCorrectedCandidateStmt.{u} ↔
      ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
        Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
        Cor13CorrectedFor.{u} φ U f :=
  Iff.rfl

/-- **Corollary 1.3, corrected, from the conclusion of Theorem 1.1 for fixed data**, through the steps of
`ParetoPeeling.Steps.Sec1.Cor13` (the reduction `cor13Corrected_of_steps`, data-pointwise). Of the hypotheses of
Theorem 1.1 only `U` open, bounded and Pareto efficient and `f` admissible are used; of its conclusion, uniqueness is
not used. -/
theorem cor13CorrectedWith_of_conclusionWith_of_steps (hS : Cor13LevelSetSolutionStep)
    (hH : Cor13HausdorffStep) {φ : PlanarNorm} {U : Set Plane} {f ū : Plane → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hf : IsAdmissibleDensity U f)
    (h : Thm11ConclusionWith.{u} φ U f ū) : Cor13CorrectedWith.{u} φ U f ū := by
  obtain ⟨hū, -, hconv⟩ := h
  obtain ⟨h1, h2, h3⟩ := hS φ U f ū hU hUb hf hū
  refine ⟨hū, h1, h2, h3, fun Ω _ P _ X hX => ?_⟩
  filter_upwards [hconv Ω P X hX, ae_forall_finite_and_subset hU hUb hf hX] with ω hω hAω t ht hreg
  exact hH φ U ū (fun n => X n ω) t hUb hPE hū.1 hAω.1 hAω.2 hω ht hreg.symm.subset

/-- `cor13CorrectedWith_of_conclusionWith_of_steps` with the limit not named. -/
theorem cor13CorrectedFor_of_conclusionFor_of_steps (hS : Cor13LevelSetSolutionStep)
    (hH : Cor13HausdorffStep) {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hf : IsAdmissibleDensity U f)
    (h : Thm11ConclusionFor.{u} φ U f) : Cor13CorrectedFor.{u} φ U f :=
  let ⟨ū, hū⟩ := h
  ⟨ū, cor13CorrectedWith_of_conclusionWith_of_steps hS hH hU hUb hPE hf hū⟩

end ParetoPeeling
