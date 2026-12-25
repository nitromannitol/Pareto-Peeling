import ParetoPeeling.Defs.Compatible
import ParetoPeeling.Defs.NDS
import ParetoPeeling.Defs.Poisson
import ParetoPeeling.Defs.Viscosity

/-!
# Section 4: viscosity solutions and basic estimates (statements)

Statements of the numbered results of Section 4 of the paper, one
`def <Name>Stmt : Prop` each, with their printed numbers:
* `Prop41CompareToNDSStmt` — Proposition 4.1 (`prop:compare_to_nds`);
* `Prop42BasicBoundaryStmt` — Proposition 4.2 (`prop:basic_boundary_condition`);
* `Lemma41ConvexEfficientStmt` — Lemma 4.1 (`lemma:convexity-and-efficient`);
* `Lemma42LInfEstimateStmt` — Lemma 4.2 (`lemma:l-inf-estimate`);
* `Lemma43BoundaryContinuityStmt` — Lemma 4.3 (`lemma:boundary-continuity`), as printed;
* `Lemma43BoundaryContinuityCorrectedStmt` — Lemma 4.3 with the quantifier order of its proof;
* `Prop43SubsolutionStmt` — Proposition 4.3 (`prop:subsolution`);
* `Prop44SupersolutionStmt` — Proposition 4.4 (`prop:supersolution`);
* `Lemma44ComparisonStmt` — Lemma 4.4 (`lemma:comparison-principle`);
* `Prop45PolyhedralCompatibleStmt` — Proposition 4.5 (`prop:polyhedral-compatibility`);
* `Prop46CounterexampleStmt` — Proposition 4.6 (`prop:counterexample`).

Definitions introduced here: the square `(-1, 1)²` (`openSquare`) and the norm
`φ(x) = max(√2 |x₁|, ‖x‖₂)` (`counterexampleNorm`) of Proposition 4.6.

**The random setting**. The data are "a Poisson process `X_{nf}` of intensity `nf` in
an open set `U`", where "`f` is a bounded, strictly positive, continuous function in `U`" (`IsAdmissibleDensity`), and
"the domain `U` [is] a bounded, open [...] subset of `ℝ²`". The paper never specifies the joint law of
`(X_{nf})_{n ∈ ℕ}` (see the module docstring of `ParetoPeeling.Defs.Poisson`); the random statements below quantify
over an *arbitrary* sequence `X : ℕ → Ω → Set Plane` on one probability space `(Ω, P)` with each `X n` an
`IsPoissonPointProcess` of mean measure `poissonIntensity U (n f)`. Then `u_n = heightReal φ (X n ω)` and
`ū_n = n^{-1/2} u_n = rescaledHeight φ n (X n ω)`; `u^*`, `u_*` (eqs. `eq:upper-half-relaxed`,
`eq:lower-half-relaxed`) are `upperHalfRelaxedLimit`, `lowerHalfRelaxedLimit` of
`fun n => rescaledHeight φ n (X n ω)`, `EReal`-valued. The junk value `⊤.toNat = 0` of `heightReal` is a.s. not hit:
`U` is bounded and `f` bounded, so `X n ω` is a.s. a finite subset of `U` and `u_n ≤ #X_n < ∞`.

Constants that the paper indexes by deterministic data only (`C_{φ,f,U}` in Lemma 4.2, `A_{φ,U,x₀}` in Lemma 4.3)
are quantified before the probability space, so they depend neither on `ω` nor on the coupling.

The hypotheses "bounded, open" and the hypotheses on `f` are standing assumptions of the paper
and are stated in every random statement. Pareto efficiency and compatibility are stated only where the
printed result uses them (Proposition 4.2, Lemma 4.3): Propositions 4.3 and 4.4 are interior statements whose
proofs do not use them.

**Reported issues (statements written as printed).**
* Lemma 4.3: with the printed quantifier order "for all `n` sufficiently large and all
  `δ ∈ (0,1)`" (one threshold `N` for all `δ`) the estimate is false; the proof bounds, for each
  fixed `δ`, the `limsup` in `n`, i.e. the threshold depends on `δ`. See `Lemma43BoundaryContinuityStmt` for the
  counterexample and `Lemma43BoundaryContinuityCorrectedStmt` for the corrected form.
* Proposition 4.4 refers to `eq:upper-half-relaxed` for `u_*`; the equation meant
  is `eq:lower-half-relaxed`. The statement below uses `lowerHalfRelaxedLimit`.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling

universe u

/-! ## Preliminaries -/

/-- **Proposition 4.1** (`prop:compare_to_nds`): given
a finite set `A ⊆ ℝ²` and `p ∈ 𝒩*`, the height function `u_A` of Pareto hull peeling (eq. `eq:height`) and the depth
function `s_A^{Q_p}` of `Q_p`-nondominated sorting satisfy `u_A ≤ s_A^{Q_p}` in `ℝ²`.

`u_A` is `ParetoPeeling.height` and `s_A^{Q_p}` is `qndsDepth (φ.flatCone p) A`, both `ℕ∞`-valued,
so no junk value is involved; `Q_p` is the flat cone `PlanarNorm.flatCone φ p` (eq. `eq:normball-flat-cones`). -/
def Prop41CompareToNDSStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ p ∈ φ.cornerSet, ∀ x : Plane,
    height φ A x ≤ qndsDepth (φ.flatCone p) A x

/-- **Proposition 4.2** (`prop:basic_boundary_condition`):
if `U` is a bounded, open, Pareto efficient set in `ℝ²`, then for any finite `A ⊆ Ū` the height
function satisfies `u_A = 0` in `ℝ² \ U`.

The height is the `ℕ∞`-valued `ParetoPeeling.height` (eq. `eq:height`), so no junk value is involved. -/
def Prop42BasicBoundaryStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane), Bornology.IsBounded U → IsOpen U → IsParetoEfficient φ U →
    ∀ A : Set Plane, A.Finite → A ⊆ closure U → ∀ x ∉ U, height φ A x = 0

/-- **Lemma 4.1** (`lemma:convexity-and-efficient`):
an open, bounded, convex set `U ⊆ ℝ²` is Pareto efficient (`int(𝒫(Ū)) = U`), for every norm `φ`.

The proof cites Durier-Michelot [Corollary 4.1] for `𝒫(Ū) ⊆ Ū` (`Ū` compact convex). -/
def Lemma41ConvexEfficientStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane), IsOpen U → Bornology.IsBounded U → Convex ℝ U →
    IsParetoEfficient φ U

/-! ## Estimates for the rescaled height functions -/

/-- **Lemma 4.2** (`lemma:l-inf-estimate`): if `φ`
satisfies eq. `eq:linear-assumption` (`PlanarNorm.HasBoundaryFacet`; the paper adds "that is, `𝒩*` is nonempty",
eq. `eq:facets_characterize`) and `U` is bounded, then there is a constant `0 < C = C_{φ,f,U} < ∞` such
that, on an event of probability 1, `limsup_{n → ∞} sup_{ℝ²} ū_n ≤ C`.

`C` is a real number, chosen before the probability space and the sequence `X` (it depends on `φ, f, U` only). The
supremum over `ℝ²` and the `limsup` are taken in `EReal`, so no junk value of `sSup` or of `Filter.limsup` on an
unbounded sequence is used. -/
def Lemma42LInfEstimateStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, limsup (fun n : ℕ => ⨆ x : Plane, (rescaledHeight φ n (X n ω) x : EReal)) atTop ≤ (C : EReal)

/-- **Lemma 4.3** (`lemma:boundary-continuity`),
**as printed**: if `U` is a bounded, open, Pareto efficient set compatible with `φ` (Definition 4.3,
`IsCompatible`), then, on an event of probability 1, for each `x₀ ∈ ∂U` there is a constant `A = A_{φ,U,x₀} > 0`
such that, for all `n` sufficiently large and all `δ ∈ (0, 1)`,
`sup_{B(x₀, δ)} u_n ≤ A (sup_U f)^{1/2} √(δ n)` (eq. `eq:holder_estimate`). In particular, `u_* = u^* = 0` on `∂U`
almost surely.

Formalization: `A : Plane → ℝ`, `x₀ ↦ A_{φ,U,x₀}`, is chosen before `f`, the probability space and `X` (the paper
writes the dependence on `f` explicitly as `(sup_U f)^{1/2}`). `B(x₀, δ)` is the closed ball (convention of
`ParetoPeeling.Defs.Plane`); `sup_{B(x₀,δ)} u_n ≤ R` is written pointwise. `sup_U f = sSup (f '' U)` is a true
supremum: `f` is bounded above on `U` and `U ≠ ∅` whenever `∂U ≠ ∅`. "For all `n` sufficiently large and all
`δ ∈ (0, 1)`" is read with one threshold for all `δ` (`∀ᶠ n in atTop, ∀ δ ∈ (0, 1)`).

**Reported: false as printed** (with this reading, for every coupling of the `X_{nf}`). Take `φ = ℓ¹` (polyhedral,
so `U = (-1, 1)²`, which is convex hence Pareto efficient, is compatible with `φ` by Proposition 4.5 and Lemma 4.1),
`f ≡ 1`, `x₀ = (0, 1)`. Here `u_n(x) ≥ 1` as soon as each of the four open quadrants at `x` contains a point of
`X_{nf}`. Given `A`, put `c = 1/(4A²)`, `δ = c/n`, `x = (0, 1 - δ) ∈ B(x₀, δ)`: the two upper quadrants at `x` lie in
the strip `(-1, 1) × (1 - δ, 1)` and each half of it holds a Poisson number of points of mean `c`, so
`P(u_n(x) ≥ 1) ≥ (1 - e^{-c})² (1 - o(1)) =: p₀ > 0`, while the bound reads `u_n(x) ≤ A √c = 1/2`. Hence
`P(the bound fails for infinitely many n) ≥ limsup_n P(it fails at n) ≥ p₀ > 0`. The proof gives, for each fixed `δ`,
a bound on `limsup_{n → ∞}`, i.e. a threshold `N(δ)`; see
`Lemma43BoundaryContinuityCorrectedStmt`. The second conclusion (`u_* = u^* = 0` on `∂U`) is unaffected. -/
def Lemma43BoundaryContinuityStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane), Bornology.IsBounded U → IsOpen U → IsParetoEfficient φ U →
    IsCompatible φ U →
    ∃ A : Plane → ℝ, (∀ x₀ ∈ frontier U, 0 < A x₀) ∧
      ∀ f : Plane → ℝ, IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P,
          (∀ x₀ ∈ frontier U, ∀ᶠ n : ℕ in atTop, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Metric.closedBall x₀ δ,
            heightReal φ (X n ω) x ≤ A x₀ * Real.sqrt (sSup (f '' U)) * Real.sqrt (δ * n)) ∧
          ∀ x₀ ∈ frontier U,
            upperHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) x₀ = 0 ∧
              lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) x₀ = 0

/-- **Lemma 4.3, corrected** (`lemma:boundary-continuity`, with the
quantifier order of its proof): if `U` is a bounded, open, Pareto efficient set compatible with `φ`,
then, on an event of probability 1, for each `x₀ ∈ ∂U` (with a constant `A = A_{φ,U,x₀} > 0`) and each
`δ ∈ (0, 1)`, for all `n` sufficiently large (depending on `δ`, `x₀` and `ω`),
`sup_{B(x₀, δ)} u_n ≤ A (sup_U f)^{1/2} √(δ n)`; and `u_* = u^* = 0` on `∂U` almost surely.

This is what the proof yields: `limsup_{n → ∞} sup_{B(x₀,δ')} ū_n ≤ 2 (A̲ [D + c δ'])^{1/2} (sup_U f)^{1/2} √δ'`
 with `D = D(δ') ≤ D(1)` for `δ' < 1`, on an event `⋂_{p ∈ 𝒩*} Ω(p)` independent of `x₀` and `δ'`; any
`A` strictly larger than the constant there turns the `limsup` bound into an eventual bound, since `sup_U f > 0`.
Conventions as in `Lemma43BoundaryContinuityStmt`. -/
def Lemma43BoundaryContinuityCorrectedStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane), Bornology.IsBounded U → IsOpen U → IsParetoEfficient φ U →
    IsCompatible φ U →
    ∃ A : Plane → ℝ, (∀ x₀ ∈ frontier U, 0 < A x₀) ∧
      ∀ f : Plane → ℝ, IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P,
          (∀ x₀ ∈ frontier U, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Metric.closedBall x₀ δ,
            heightReal φ (X n ω) x ≤ A x₀ * Real.sqrt (sSup (f '' U)) * Real.sqrt (δ * n)) ∧
          ∀ x₀ ∈ frontier U,
            upperHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) x₀ = 0 ∧
              lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) x₀ = 0

/-! ## Half-relaxed limits are sub- and supersolutions -/

/-- **Proposition 4.3** (`prop:subsolution`): on an
event of probability 1, the upper half-relaxed limit `u^*` (eq. `eq:upper-half-relaxed`) satisfies
`H̄_φ(Du^*) ≤ f` in `U` in the viscosity sense (Definition 4.1(i)).

`u^*` is `EReal`-valued (it is finite only under eq. `eq:linear-assumption`, by Lemma 4.2, which the printed result
does not assume), so the subsolution property is `IsViscositySubsolutionEReal` (it includes `u^* ∈ USC(U)`).
`H̄_φ` is `PlanarNorm.effHamiltonian`, finite by Proposition 2.6. -/
def Prop43SubsolutionStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U →
    IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, IsViscositySubsolutionEReal φ.effHamiltonian f U
        (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω))

/-- **Proposition 4.4** (`prop:supersolution`): if
`φ` satisfies eq. `eq:linear-assumption` (`PlanarNorm.HasBoundaryFacet`), then, on an event of probability 1, the
lower half-relaxed limit `u_*` satisfies `H̄_φ(Du_*) ≥ f` in `U` in the viscosity sense (Definition 4.1(ii)).

The printed reference to `eq:upper-half-relaxed` for `u_*` is a typo for `eq:lower-half-relaxed`;
`u_*` is `lowerHalfRelaxedLimit`. It is `EReal`-valued (the paper's proof treats the case
`u_* ≡ ∞`), so the supersolution property is `IsViscositySupersolutionEReal` (it includes `u_* ∈ LSC(U)`). -/
def Prop44SupersolutionStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, IsViscositySupersolutionEReal φ.effHamiltonian f U
        (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω))

/-! ## Comparison principle -/

/-- **Lemma 4.4** (`lemma:comparison-principle`): let
`f > 0` in `U`, an open, bounded set in `ℝ²`. If `w ∈ USC(Ū)` satisfies `H̄_φ(Dw) ≤ f` in `U`, `v ∈ LSC(Ū)` satisfies
`H̄_φ(Dv) ≥ f` in `U`, and `v ≥ w` on `∂U`, then `v ≥ w` in `U`.

`w` and `v` are real-valued, as `USC(Ū)`, `LSC(Ū)` are in the paper (Crandall-Ishii-Lions): with `EReal` values the
statement fails (`w = ⊤ · 1_{x₀}` for one `x₀ ∈ U` is an `EReal` subsolution, no test function touching it at `x₀`).
`f` is the paper's density, continuous in `U` by the standing assumption; this continuity is what the
strict comparison principle of Crandall-Ishii-Lions invoked in the proof uses, so it is stated. -/
def Lemma44ComparisonStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U →
    (∀ x ∈ U, 0 < f x) → ContinuousOn f U →
    ∀ w v : Plane → ℝ, UpperSemicontinuousOn w (closure U) → LowerSemicontinuousOn v (closure U) →
      IsViscositySubsolution φ.effHamiltonian f U w → IsViscositySupersolution φ.effHamiltonian f U v →
      (∀ x ∈ frontier U, w x ≤ v x) → ∀ x ∈ U, w x ≤ v x

/-! ## Compatibility -/

/-- **Proposition 4.5** (`prop:polyhedral-compatibility`):
if `φ` is a polyhedral norm (Definition 2.1, `PlanarNorm.IsPolyhedral`) and `U ⊆ ℝ²` is a bounded, open, Pareto
efficient set, then `U` is compatible with `φ` (Definition 4.3, `IsCompatible`). -/
def Prop45PolyhedralCompatibleStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane), φ.IsPolyhedral → Bornology.IsBounded U → IsOpen U →
    IsParetoEfficient φ U → IsCompatible φ U

/-- The open square `(-1, 1)² ⊆ ℝ²` of Proposition 4.6 (`prop:counterexample`).
-/
def openSquare : Set Plane :=
  {x | x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}

/-- The norm `φ(x) = max(√2 |x₁|, ‖x‖₂)` of Proposition 4.6 (`prop:counterexample`),
as the supremum of the seminorms `x ↦ |√2 x₁|` and `x ↦ ‖x‖₂` (`counterexampleNorm_apply`); the
paper's first coordinate `x₁` is `x 0`. -/
noncomputable def counterexampleNorm : PlanarNorm where
  toSeminorm :=
    (normSeminorm ℝ ℝ).comp (Real.sqrt 2 • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)).toLinearMap ⊔
      normSeminorm ℝ Plane
  eq_zero_of_map_eq_zero' x hx := by
    apply norm_le_zero_iff.mp
    calc ‖x‖ = normSeminorm ℝ Plane x := rfl
      _ ≤ _ := Seminorm.le_def.mp le_sup_right x
      _ = 0 := hx

/-- `counterexampleNorm x = max(√2 |x₁|, ‖x‖₂)`. -/
lemma counterexampleNorm_apply (x : Plane) :
    counterexampleNorm x = max (Real.sqrt 2 * |x 0|) ‖x‖ := by
  show ((normSeminorm ℝ ℝ).comp _ ⊔ normSeminorm ℝ Plane) x = _
  rw [Seminorm.sup_apply, Seminorm.comp_apply, coe_normSeminorm, coe_normSeminorm]
  simp [abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- **Proposition 4.6** (`prop:counterexample`): if
`U = (-1, 1)²`, `φ(x) = max(√2 |x₁|, ‖x‖₂)` and `f ≡ 1`, then `U` is not compatible with `φ` and eq. `eq:eikonal`
(`H̄_φ(Du) = f` in `U`, `u = 0` on `∂U`) has no viscosity solution (Definition 4.2,
`IsViscositySolutionDirichlet`). -/
def Prop46CounterexampleStmt : Prop :=
  ¬ IsCompatible counterexampleNorm openSquare ∧
    ¬ ∃ u : Plane → ℝ,
      IsViscositySolutionDirichlet counterexampleNorm.effHamiltonian (fun _ => 1) openSquare u

end ParetoPeeling
