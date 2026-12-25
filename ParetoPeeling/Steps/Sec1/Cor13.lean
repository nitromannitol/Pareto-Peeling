import ParetoPeeling.Statements.Section1
import ParetoPeeling.Steps.Sec4.Lemma42

/-!
# Corollary 1.3: steps

Corollary 1.3 (`cor:level-set`),
`Cor13LevelSetStmt` (ParetoPeeling/Statements/Section1.lean), split into steps, with Theorem 1.1
(`Thm11ParetoConvergenceStmt`) as the explicit hypothesis: the function `ū` of Corollary 1.3 is the viscosity solution
of eq. `eq:eikonal` given by Theorem 1.1.

* `Cor13LevelSetSolutionStep` (deterministic): for a viscosity solution `ū` of the
  Dirichlet problem eq. `eq:eikonal`, `v(x, t) = ū(x) - t` is a viscosity solution of eq. `eq:level-set`,
  `E_0 = U`, and there is no fattening.
* `Cor13HausdorffStep` (deterministic): if the rescaled height functions of finite sets `A n ⊆ U`
  converge uniformly to `ū` in `Ū`, then `closure E_{⌊√n t⌋}(A n) → closure E_t` in the Hausdorff metric at each level
  `t > 0` with `{x ∈ Ū | ū(x) ≥ t} ⊆ closure E_t`.
* `Cor13PoissonHausdorffAllLevelsStep`: the printed claim ("follows immediately") at every level
  `t > 0`, for the Poisson processes `X_{nf}`. This is a gap of the printed proof: uniform convergence gives the Hausdorff
  convergence only at the levels of `Cor13HausdorffStep`; at `t = max ū` (where `E_t = ∅`) and at values of strict
  local maxima of `ū` the printed proof says nothing. It is not proved here, and the corrected statement
  does not use it.

`cor13_of_steps` reduces the printed statement (through the gap step); `cor13Corrected_of_steps` reduces the
corrected candidate `Cor13LevelSetCorrectedCandidateStmt`, all of whose steps are proved in
`ParetoPeeling.Proofs.Sec1.LevelSet`.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-! ## The corrected candidate -/

/-- **Corollary 1.3, corrected candidate** (`cor:level-set`):
as `Cor13LevelSetStmt`, except that the almost sure Hausdorff convergence
`closure E^{(n)}_{⌊n^{1/2} t⌋} → closure E_t` is asserted only at the levels `t > 0` with
`closure {x ∈ U | ū(x) > t} = {x ∈ Ū | ū(x) ≥ t}` (`closure (geometricFlow U ū t)`; the inclusion `⊆` always holds
for `ū ∈ C(Ū)`). These are the levels at which the printed proof (uniform convergence of `ū_n` to `ū`)
applies. They include every `t > max_Ū ū` (both sides empty), but not `t = max_Ū ū` (there `E_t = ∅` while
`{ū ≥ t}` is nonempty) nor the values of strict local maxima of `ū`. The almost sure event does not depend on `t`. -/
def Cor13LevelSetCorrectedCandidateStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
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

/-! ## The steps -/

/-- **Step (deterministic part of Corollary 1.3)**:
let `U` be open and bounded, `f` admissible and `ū` a viscosity solution of the Dirichlet problem eq. `eq:eikonal`,
`H̄_φ(Dū) = f` in `U`, `ū = 0` on `∂U`. Then
1. `v(x, t) = ū(x) - t` (eq. `eq:arrival-time`) is a viscosity solution of eq. `eq:level-set`,
   `√f v_t + √(H̄_φ(Dv)) = 0` in `U × (0, ∞)`;
2. `E_0 = {x ∈ U | ū(x) > 0} = U`;
3. no fattening: `{x ∈ U | ū(x) = t}` has empty interior for each `t ≥ 0` (a constant touching `ū`
   from below at an interior point would give `0 = H̄_φ(0) ≥ f(x₀) > 0`). -/
def Cor13LevelSetSolutionStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f ū : Plane → ℝ), IsOpen U → Bornology.IsBounded U →
    IsAdmissibleDensity U f → IsViscositySolutionDirichlet φ.effHamiltonian f U ū →
    IsLevelSetViscositySolution φ.effHamiltonian f U (levelSetFunction ū) ∧
      geometricFlow U ū 0 = U ∧
      (∀ t : ℝ, 0 ≤ t → interior {x ∈ U | levelSetFunction ū (x, t) = 0} = ∅)

/-- **Step (Hausdorff convergence from uniform convergence)**:
let `U` be bounded and Pareto efficient, `ū ∈ C(Ū)`, and `A n ⊆ U` finite sets whose rescaled height functions
`n^{-1/2} u_{A n}` converge to `ū` uniformly in `Ū`. Then `closure E_{⌊√n t⌋}(A n) → closure E_t` in the Hausdorff
metric for every level `t > 0` with `{x ∈ Ū | ū(x) ≥ t} ⊆ closure E_t`, `E_t = {x ∈ U | ū(x) > t}`. -/
def Cor13HausdorffStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (ū : Plane → ℝ) (A : ℕ → Set Plane) (t : ℝ),
    Bornology.IsBounded U → IsParetoEfficient φ U → ContinuousOn ū (closure U) →
    (∀ n, (A n).Finite) → (∀ n, A n ⊆ U) →
    TendstoUniformlyOn (fun n => rescaledHeight φ n (A n)) ū atTop (closure U) → 0 < t →
    {x ∈ closure U | t ≤ ū x} ⊆ closure (geometricFlow U ū t) →
    TendstoHausdorff (fun n => closure (peel φ (A n) ⌊Real.sqrt n * t⌋₊)) (closure (geometricFlow U ū t))

/-- **The step at every level (not proved here; not used by the corrected statement)** ("follows
immediately from the fact that `∂E_t` has empty interior and `ū_n → u` uniformly in `Ū`"): under the hypotheses of
Theorem 1.1, if the rescaled height functions of the Poisson processes `X_{nf}` converge a.s. uniformly in `Ū` to `ū`,
then a.s. `closure E^{(n)}_{⌊√n t⌋} → closure E_t` in the Hausdorff metric for every `t > 0`.

Uniform convergence only gives the levels of `Cor13HausdorffStep`. At `t = max ū`, `E_t = ∅`, and the claim requires
`E^{(n)}_{⌊√n t⌋} = ∅` for all large `n`, i.e. `max u_n < ⌊√n max ū⌋` eventually, a statement on the fluctuations of
the heights that uniform convergence (an `o(√n)` error) does not give; similarly at values of strict local maxima. -/
def Cor13PoissonHausdorffAllLevelsStep : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f ū : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    IsViscositySolutionDirichlet φ.effHamiltonian f U ū →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      (∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)) →
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
        TendstoHausdorff (fun n => closure (peel φ (X n ω) ⌊Real.sqrt n * t⌋₊))
          (closure (geometricFlow U ū t))

/-! ## The reductions -/

/-- The points of a Poisson process of intensity `nf` in a bounded `U` are a.s. finite in number and lie in `U`,
for all `n` simultaneously. -/
lemma ae_forall_finite_and_subset {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Set Plane}
    (hX : ∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, (∀ n, (X n ω).Finite) ∧ ∀ n, X n ω ⊆ U := by
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := ae_all_iff.2 fun n =>
    ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← sdiff_eq, sdiff_eq_empty] at hω
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  filter_upwards [hsub, hfin] with ω h1 h2 using ⟨h2, h1⟩

/-- **Corollary 1.3, corrected candidate, from its steps** and Theorem 1.1. -/
theorem cor13Corrected_of_steps (h11 : Thm11ParetoConvergenceStmt.{u}) (hS : Cor13LevelSetSolutionStep)
    (hH : Cor13HausdorffStep) : Cor13LevelSetCorrectedCandidateStmt.{u} := by
  intro φ U f hφ hU hUb hPE hC hf
  obtain ⟨ū, hū, -, hconv⟩ := h11 φ U f hφ hU hUb hPE hC hf
  obtain ⟨h1, h2, h3⟩ := hS φ U f ū hU hUb hf hū
  refine ⟨ū, hū, h1, h2, h3, fun Ω _ P _ X hX => ?_⟩
  filter_upwards [hconv Ω P X hX, ae_forall_finite_and_subset hU hUb hf hX] with ω hω hAω t ht hreg
  exact hH φ U ū (fun n => X n ω) t hUb hPE hū.1 hAω.1 hAω.2 hω ht hreg.symm.subset

/-- **Corollary 1.3 as printed, from its steps** and Theorem 1.1; the step `Cor13PoissonHausdorffAllLevelsStep`
is the gap of the printed proof. It is a hypothesis here and is not proved. -/
theorem cor13_of_steps (h11 : Thm11ParetoConvergenceStmt.{u}) (hS : Cor13LevelSetSolutionStep)
    (hG : Cor13PoissonHausdorffAllLevelsStep.{u}) : Cor13LevelSetStmt.{u} := by
  intro φ U f hφ hU hUb hPE hC hf
  obtain ⟨ū, hū, -, hconv⟩ := h11 φ U f hφ hU hUb hPE hC hf
  obtain ⟨h1, h2, h3⟩ := hS φ U f ū hU hUb hf hū
  exact ⟨ū, hū, h1, h2, h3, fun Ω _ P _ X hX =>
    hG φ U f ū hφ hU hUb hPE hC hf hū Ω P X hX (hconv Ω P X hX)⟩

end ParetoPeeling
