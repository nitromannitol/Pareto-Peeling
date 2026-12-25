import ParetoPeeling.Defs.Compatible
import ParetoPeeling.Defs.LevelSet
import ParetoPeeling.Defs.Poisson

/-! # Section 1: statements of the main results

Statements of the numbered results of Section 1, as
`def <Name>Stmt : Prop` each, with their printed numbers:
* `Thm11ParetoConvergenceStmt` — Theorem 1.1 (`theorem:pareto-convergence`): existence, uniqueness and
  a.s. uniform convergence;
* `Thm11HamiltonianStmt` — the description of `H̄_φ` in the last sentence of Theorem 1.1;
* `Cor11ConvexPeelingStmt` — Corollary 1.1 (`cor:convex-peeling`);
* `Cor12CompatibleCounterexampleStmt` — Corollary 1.2 (`cor:compatible-counterexample`);
* `Cor13LevelSetStmt` — Corollary 1.3 (`cor:level-set`).

Conventions (as in `ParetoPeeling.Statements.Section4`).
* The random data: "a Poisson process `X_{nf}` of intensity `nf` in `U`" is, for each `n`, a random set
  `X n : Ω → Set Plane` that is a Poisson point process (`IsPoissonPointProcess`) with mean measure
  `poissonIntensity U (n f)` under a probability measure `P`, on an arbitrary probability space `Ω`. The sequence
  `(X n)` is arbitrary: no coupling between different `n` is assumed (the paper fixes none). "On an event of
  probability 1" is `∀ᵐ ω ∂P`.
* `u_n = u_{X_{nf}}` and `ū_n = n^{-1/2} u_n` are `heightReal φ (X n ω)` and
  `rescaledHeight φ n (X n ω)`.
* Deterministic objects (the limit `ū`) are quantified before the probability space: the limit does not depend on
  `Ω`, `P`, `X` or `ω`.
* The standing assumptions (`U` open; `f` bounded, strictly positive and continuous in `U`:
  `IsAdmissibleDensity U f`) are hypotheses of every statement. The requirements (`U` bounded, Pareto
  efficient, compatible with `φ`) are hypotheses wherever the printed statement makes them (Theorem 1.1, Corollary 1.3)
  or exhibits them (Corollary 1.2).

Reported issues (see the docstrings).
* Corollary 1.1 and Corollary 1.2 state no probabilistic quantifier; the statements here are the almost sure ones
  given by their proofs.
* Corollary 1.1: the proof applies Proposition 4.4, whose hypothesis eq. `eq:linear-assumption` is exactly
  what fails here (a gap in the printed proof).
* Corollary 1.3, "for each `t > 0`": the printed proof does not cover levels `t` where
  `closure {ū > t} ≠ {ū ≥ t}`, e.g. `t = max ū`; stated as printed.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling

universe u

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1** (`theorem:pareto-convergence`): if
`φ` satisfies eq. `eq:linear-assumption` (`PlanarNorm.HasBoundaryFacet`) and `U` is a bounded, open, Pareto efficient
set in `ℝ²` that is compatible with `φ` (Definition 4.3, `IsCompatible`), and `f` is bounded, strictly positive and
continuous in `U`, then the Dirichlet problem eq. `eq:eikonal`, `H̄_φ(Dū) = f` in `U`, `ū = 0` on `∂U`, has
a viscosity solution `ū` (Definition 4.2, `IsViscositySolutionDirichlet`), it is unique on `Ū`, and, on an event of
probability 1, the rescaled height functions `ū_n = n^{-1/2} u_{X_{nf}}` converge to `ū` uniformly in `Ū`.

Uniqueness is stated on `Ū` (`EqOn u ū (closure U)`): a solution of eq. `eq:eikonal` is a function on `Ū`, and the
values of a total function `Plane → ℝ` outside `Ū` are not constrained. The description of `H̄_φ` in the last
sentence of the theorem is `Thm11HamiltonianStmt`. -/
def Thm11ParetoConvergenceStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
      (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U u → EqOn u ū (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

/-- **Theorem 1.1, last sentence** (`theorem:pareto-convergence`;
"see eq. `eq:effective-hamiltonian` below for the formula"): under eq. `eq:linear-assumption`, `H̄_φ` is
a non-negative (and finite: `PlanarNorm.effHamiltonianE` never takes the value `∞`), continuous Hamiltonian that only
depends on `{φ ≤ 1}` and is neither convex nor coercive.

"Coercive" is `H̄_φ(ξ) → ∞` as `|ξ| → ∞` (`Tendsto _ (cocompact Plane) atTop`). Non-negativity is
`PlanarNorm.zero_le_effHamiltonian`; finiteness and continuity are `Prop26ContinuityStmt` (Proposition 2.6); the
non-coercivity is a consequence of Proposition 2.4 (`Prop24NoncoerciveStmt`); the non-convexity is also claimed
("the Hamiltonian is always non-convex and non-coercive") without a numbered proof. -/
def Thm11HamiltonianStmt : Prop :=
  ∀ φ : PlanarNorm, φ.HasBoundaryFacet →
    (∀ ξ : Plane, φ.effHamiltonianE ξ ≠ ⊤) ∧ (∀ ξ : Plane, 0 ≤ φ.effHamiltonian ξ) ∧
      Continuous φ.effHamiltonian ∧
      (∀ ψ : PlanarNorm, {x : Plane | ψ x ≤ 1} = {x : Plane | φ x ≤ 1} →
        ψ.effHamiltonian = φ.effHamiltonian) ∧
      ¬ ConvexOn ℝ univ φ.effHamiltonian ∧ ¬ Tendsto φ.effHamiltonian (cocompact Plane) atTop

/-! ## Corollary 1.1 -/

/-- **Corollary 1.1** (`cor:convex-peeling`): if
`{φ ≤ 1}` is strictly convex, i.e. if eq. `eq:linear-assumption` does not hold, then `ū_n → ∞` locally uniformly in
`U`.

* The hypothesis is the printed "eq. `eq:linear-assumption` does not hold", `¬ φ.HasBoundaryFacet`; it is equivalent to
  `φ.IsStrictlyConvexBall` (`𝒩* = ∅`, Definition 2.1) by `PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty`
  (eq. `eq:facets_characterize`, `ParetoPeeling.Infra.NormGeometry`).
* "Locally uniformly in `U`" is: uniformly on every compact subset `K` of the open set `U`.
* The printed statement has no probabilistic quantifier; the statement is the almost sure one of the proof
  (via the a.s. Proposition 4.4 and `u_* ≡ ∞`).
* `U` is assumed open and bounded and `f` admissible (the hypotheses of Proposition 4.4 used by the proof); Pareto
  efficiency and compatibility are not used by the proof and are not assumed.
* Gap in the printed proof: the proof applies Proposition 4.4 (`Prop44SupersolutionStmt`), whose hypothesis
  eq. `eq:linear-assumption` is exactly the one that fails here. -/
def Cor11ConvexPeelingStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), ¬ φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K → K ⊆ U → ∀ M : ℝ,
        ∀ᶠ n in atTop, ∀ x ∈ K, M ≤ rescaledHeight φ n (X n ω) x

/-! ## Corollary 1.2 -/

/-- **Corollary 1.2** (`cor:compatible-counterexample`):
there are a norm `φ` satisfying eq. `eq:linear-assumption` and an open, bounded, Pareto efficient set
`U ⊆ ℝ²` that is not compatible with `φ`, for which the rescaled height functions do not converge uniformly to a
continuous function in `Ū`.

* The density `f` of the Poisson processes `X_{nf}` is part of the data; it is existentially quantified, subject to
  the standing assumption (`IsAdmissibleDensity U f`). The proof takes the data of
  Proposition 4.6: `U = (-1, 1)²`, `φ(x) = max(√2 |x₁|, ‖x‖₂)`, `f ≡ 1`.
* The printed statement has no probabilistic quantifier; the statement is the almost sure one of the proof
  (via the a.s. Propositions 4.3 and 4.4): for every sequence of Poisson processes `X n` of intensity
  `nf` in `U`, almost surely there is no `ū ∈ C(Ū)` with `ū_n → ū` uniformly in `Ū`. -/
def Cor12CompatibleCounterexampleStmt : Prop :=
  ∃ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet ∧ IsOpen U ∧
    Bornology.IsBounded U ∧ IsParetoEfficient φ U ∧ ¬ IsCompatible φ U ∧ IsAdmissibleDensity U f ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ¬ ∃ ū : Plane → ℝ, ContinuousOn ū (closure U) ∧
        TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

/-! ## Corollary 1.3 -/

/-- **Corollary 1.3** (`cor:level-set`), as printed:
under the hypotheses of Theorem 1.1, let `E^{(n)}_k` be the Pareto hull peeling process of `X_{nf}`
(`peel φ (X n ω) k`). With probability one, `closure E^{(n)}_{⌊n^{1/2} t⌋} → closure E_t` in the Hausdorff
metric (`TendstoHausdorff`) for each `t > 0`, where `(E_t)_{t ≥ 0}` is the generalized level set evolution with
velocity eq. `eq:normal-velocity` and initial datum `E_0 = U`.

`(E_t)` is `geometricFlow U ū` (eq. `eq:geometric-flow`), built from the solution `ū` of eq. `eq:eikonal` of
Theorem 1.1 (unique on `Ū`). That it is the generalized level set evolution with velocity eq. `eq:normal-velocity`
and initial datum `E_0 = U`, in the sense of Barles-Souganidis [BS98], is stated by the properties the
paper establishes for it:
1. `v(x, t) = ū(x) - t` (eq. `eq:arrival-time`) is a viscosity solution of eq. `eq:level-set` in `U × (0, ∞)`
   (`IsLevelSetViscositySolution`; "they are a generalized level set evolution");
2. `E_0 = U` (the initial datum);
3. no fattening: for each `t ≥ 0` the level set `{x ∈ U | v(x, t) = 0}` has empty interior (by
   [BS98, Proposition 2.2] the evolution is unique if and only if there is no fattening).
The identification of these properties with the [BS98] notion is the cited result and is not formalized.

* `⌊n^{1/2} t⌋` is `⌊√n * t⌋₊` (`Nat.floor`, equal to the integer part since `t > 0`). For the finitely many `n`
  with `⌊√n t⌋ = 0` the Lean convention `peel φ A 0 = univ` is used; it does not affect the limit.
* The almost sure event does not depend on `t` ("with probability one, ... for each `t > 0`").
* Not covered by the printed proof for some `t > 0` (stated as printed): Hausdorff convergence of
  the closed super-level sets follows from uniform convergence only when `closure {x ∈ U | ū > t}` equals
  `{x ∈ Ū | ū ≥ t}`, which fails at `t = max ū` (there `E_t = ∅`, so convergence requires
  `E^{(n)}_{⌊√n t⌋} = ∅` for all large `n`, i.e. `max u_n < ⌊√n max ū⌋ + O(1)` eventually) and at the values of
  strict local maxima of `ū`. The proof ("follows immediately") does not address these levels. -/
def Cor13LevelSetStmt : Prop :=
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
          TendstoHausdorff (fun n => closure (peel φ (X n ω) ⌊Real.sqrt n * t⌋₊))
            (closure (geometricFlow U ū t))

end ParetoPeeling
