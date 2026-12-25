import ParetoPeeling.External.LongestChainBox
import ParetoPeeling.Statements.Section1
import ParetoPeeling.Statements.Section2
import ParetoPeeling.Statements.Section3
import ParetoPeeling.Statements.Section4
import ParetoPeeling.Statements.Section6
import ParetoPeeling.Statements.Section7
import ParetoPeeling.Statements.Section7Cones
import ParetoPeeling.Statements.Section8
import ParetoPeeling.Proofs.Sec1.Thm11
import ParetoPeeling.Steps.Sec1.Cor11
import ParetoPeeling.Proofs.Sec1.CompatibleCounterexample
import ParetoPeeling.Proofs.Sec1.LevelSet
import ParetoPeeling.Proofs.Sec1.Cor13Refutation
import ParetoPeeling.Proofs.Sec1.Hamiltonian
import ParetoPeeling.Steps.Sec2.Prop21
import ParetoPeeling.Steps.Sec2.Cor21
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Proofs.Sec2.Duality
import ParetoPeeling.Proofs.Sec2.LocalBoundedness
import ParetoPeeling.Proofs.Sec2.AffineInvariance
import ParetoPeeling.Proofs.Sec3.LongestChain
import ParetoPeeling.Proofs.Sec3.NDSConsistency
import ParetoPeeling.Proofs.Sec3.Lemma31Printed
import ParetoPeeling.Steps.Sec4.Prop41
import ParetoPeeling.Steps.Sec4.Prop42
import ParetoPeeling.Steps.Sec4.Prop44
import ParetoPeeling.Proofs.Sec4.Geometry
import ParetoPeeling.Proofs.Sec4.LInfEstimate
import ParetoPeeling.Proofs.Sec4.BoundaryContinuity
import ParetoPeeling.Proofs.Sec4.Comparison
import ParetoPeeling.Proofs.Sec4.Counterexample
import ParetoPeeling.Proofs.Sec4.Lemma43Printed
import ParetoPeeling.Proofs.Sec4.Prop43Refutation
import ParetoPeeling.Proofs.Sec4.Prop43Conditional
import ParetoPeeling.Proofs.Sec6.Lemma63Printed
import ParetoPeeling.Proofs.Sec6.Legendre
import ParetoPeeling.Proofs.Sec6.ConeReduction
import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution
import ParetoPeeling.Steps.Sec7.Prop71
import ParetoPeeling.Steps.Sec7.Prop72
import ParetoPeeling.Proofs.Sec7.BoxGrowth
import ParetoPeeling.Proofs.Sec7.SpecialPareto
import ParetoPeeling.Proofs.Sec7.Cones
import ParetoPeeling.Proofs.Sec7.PlanarGrowth
import ParetoPeeling.Proofs.Sec7.DualOne
import ParetoPeeling.Proofs.Sec7.DualTwo
import ParetoPeeling.Proofs.Sec7.Nonzero
import ParetoPeeling.Proofs.Sec7.ReducedGrowth
import ParetoPeeling.Proofs.Sec7.SpecialGrowth
import ParetoPeeling.Proofs.Sec8.ConvexHull
import ParetoPeeling.Proofs.Sec8.PoissonRealizationRd
import ParetoPeeling.Proofs.Sec8.Thm81
import ParetoPeeling.Proofs.Sec8.Thm81CellsConcentration
import ParetoPeeling.Proofs.Sec8.Thm81GrowthReduction
import ParetoPeeling.Proofs.Sec8.Thm81Refutation
import ParetoPeeling.Proofs.Corrected.ConstantConvex
import ParetoPeeling.Proofs.Corrected.ConstantConvexFormula
import ParetoPeeling.Proofs.Corrected.OnePairConvergence
import ParetoPeeling.Steps.Corrected.GeneralTheorem
import ParetoPeeling.Steps.Corrected.GeneralIdentification
import ParetoPeeling.Proofs.Corrected.Cor13Transfer
import ParetoPeeling.Proofs.Corrected.CorollaryJ
import ParetoPeeling.Proofs.Corrected.InverseRootExistence

/-!
# Final assembly: one theorem per numbered result

For every numbered result of the paper (printed numbers, in the order of the paper)
this module states one theorem `<name>_final`. Planar convergence declarations retain
`LongestChainBoxInput` (Calder 2016, Theorem 3) as an explicit hypothesis; it is proved as
`longestChainBoxInput_holds`, and the hypothesis-free forms are in `ParetoPeeling.Assembly.Unconditional` and
`ParetoPeeling.Assembly.UnconditionalCorrected`. Talagrand 1995, Theorem 4.1.1, is proved as
`HigherDim.talagrandProductConcentrationInput_holds`.

* A result that is proved outright has `<name>_final : <Name>Stmt`.
* A result proved from a literature input has that input as an explicit hypothesis
  (`(hI : LongestChainBoxInput) → <Name>Stmt`).
* For a printed statement that is refuted (Lemma 2.3, Corollary 2.3, Lemma 4.3, Lemma 6.3) the corrected statement is
  assembled (corrected forms, as support statements), and the Lean evidence for
  the printed one is recorded: `lemma23Printed_false`, `cor23Printed_false`, `lemma43Printed_false` refute the printed
  statements, and `lemma63Printed_false` refutes the printed Lemma 6.3. For Lemma 3.1 both the
  printed form (finite `A`) and the corrected support form are assembled; both are proved.
* Proposition 4.3 and the printed Dirichlet formulation of Theorem 1.1 are false as stated (counterexample with `φ = ℓ¹`,
  `U = (-20, 20)²`, `ParetoPeeling.Steps.Sec4.Prop43Refutation`). The Lean refutations `prop43_false` and
  `thm11_false` use only `LongestChainBoxInput` (through Proposition 3.1 for strict anti-diagonal chains). Corollary 1.2
  does not depend on Proposition 4.3 (`cor12`).
* Corollary 1.3 is false as stated from `LongestChainBoxInput` (`cor13_false`). A corrected candidate
  (`Cor13LevelSetCorrectedCandidateStmt`, Hausdorff convergence only at the levels `t` with
  `closure {ū > t} = {ū ≥ t}`) is a support statement; `cor13Corrected` (`ParetoPeeling.Proofs.Sec1.LevelSet`) derives it
  from the printed Dirichlet formulation, which fails under the input (`thm11_false`), so the corrected forms are
  proved from the input on the data classes Q, I, A, H below.

Theorem 8.1 as printed is refuted in dimension 3 (`thm81_false`), using the thin-domain profile and Poisson shell
growth. Its replacement `Thm81ReplacementStmt` is proved
(`thm81Replacement_unconditional`, ParetoPeeling/Proofs/Thm81/ReplacementFinal.lean). Conjecture 8.1 is a conjecture, with no proof expected.

The corrected Theorem 1.1 is `thm11General_final` (Theorem G in the names below), the
finite-witness least-supersolution theorem. Its coincidence cases, in which the limit is the
Dirichlet viscosity solution, include
Theorems Q and I (`thm11QuasiconcaveIdentified_final`, `thm11Identified_final`: identification of the limit
of `Thm11GeneralStmt`
with a Dirichlet viscosity solution with convex positive superlevel sets, locally semiconcave for I),
Theorem A (`thm11ConstantConvex_final`, `thm11ConstantConvexFormula_final`: constant density on a convex
domain) and Theorem H (`thm11OnePair_final`: one opposite pair of facets), each proved from
`LongestChainBoxInput` (the formula outright), with hypothesis examples showing that A and H are not vacuous.
Corollary 1.3, corrected, is transferred from the conclusion of Theorem 1.1 for fixed data
(`cor13Corrected_of_conclusion_final`) to the four data classes Q, I, A, H (`cor13Corrected*_final`), from
`LongestChainBoxInput`. The density corollaries of `Thm11GeneralStmt`, Theorem R (`thm11InverseRootConvex_final`: convex
inverse square-root density on a convex domain) and Theorem J (`thm11LevelDensity_final`: densities that are
functions of the support envelope), are proved from `LongestChainBoxInput`. Theorem B (product densities) and Theorems K and L (sharpness of H) are proved from `LongestChainBoxInput`.

`ParetoPeeling.Assembly.Audit` checks the type of every `_final` theorem and prints its axioms.
-/

namespace ParetoPeeling

universe u u'

/-! ## Section 1 -/

/-- **The printed Dirichlet formulation of Theorem 1.1 fails in general** (`theorem:pareto-convergence`): for `φ = ℓ¹`, `U = (-20, 20)²` (compatible, with a boundary facet) and a continuous
admissible density (`density λ`: four walls of density `1`, two chain rectangles of density `λ`, background
`λ·10⁻¹⁰`), the hypotheses of Theorem 1.1 hold,
but almost surely the upper half-relaxed limit `u^*` is not a viscosity subsolution of `H̄_φ(Du) = f` at a point
where `H̄_φ(Dψ) ≥ ⟨Dψ, e₁⟩⟨Dψ, e₂⟩ > f` for a smooth test function `ψ` touching `u^*` from above, while a uniform limit
would be one. From `LongestChainBoxInput` (Proposition 3.1 for strict anti-diagonal chains, through the reflection
`(z₁, z₂) ↦ (z₁, -z₂)`); wall heights from Lemma 7.4. `Prop43Refutation.not_thm11ParetoConvergenceStmt`
(`ParetoPeeling.Proofs.Sec4.Prop43Refutation`). -/
theorem thm11_false (hI : LongestChainBoxInput) : ¬ Thm11ParetoConvergenceStmt.{u} :=
  Prop43Refutation.not_thm11ParetoConvergenceStmt hI

/-- **Printed Dirichlet formulation, conditional**: under the backward-cone drop hypothesis, convergence follows
from `LongestChainBoxInput` (`ParetoPeeling.Steps.Sec4.Prop43Conditional`). -/
theorem thm11Conditional_final (hI : LongestChainBoxInput) : Thm11ConditionalStmt.{u} :=
  thm11Conditional hI

/-- **Theorem 1.1, last sentence**: properties of `H̄_φ` (finite, non-negative, continuous, depends
only on `{φ ≤ 1}`, neither convex nor coercive): proved (non-convexity has no printed proof). -/
theorem thm11Hamiltonian_final : Thm11HamiltonianStmt := thm11Hamiltonian

/-- **Corollary 1.1** (`cor:convex-peeling`): from `LongestChainBoxInput` alone (through Lemma 4.2 and
Proposition 4.4), by a route that avoids the gap of the printed proof, which applies Proposition 4.4 where its facet hypothesis
fails (`cor11_of_lemma42_prop44`). -/
theorem cor11_final (hI : LongestChainBoxInput) : Cor11ConvexPeelingStmt.{u} :=
  cor11_of_lemma42_prop44 (lemma42_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI))
    (prop44_of_prop61_lemmas (prop61 hI) (lemma71 (lemma62 thm21) thm21) (lemma72Exists lemma76) lemma73)

/-- **Corollary 1.2** (`cor:compatible-counterexample`): from `LongestChainBoxInput` alone (through
Proposition 4.4), by a route that avoids Proposition 4.3 (`cor12`): the lower half-relaxed limit is a viscosity
supersolution vanishing on `∂U` (Propositions 4.4, 4.2), and no such function exists for the norm of Proposition 4.6
(Lemma 4.4 against the subsolutions of the proof of Proposition 4.6). -/
theorem cor12_final (hI : LongestChainBoxInput) : Cor12CompatibleCounterexampleStmt.{u} := cor12 hI

/-- **Corollary 1.3 is false as stated** (`cor:level-set`), from the longest-chain input.
For the data of the counterexample to Proposition 4.3, Hausdorff convergence at every positive level contradicts the strict excess of the
upper half-relaxed limit over the viscosity solution. -/
theorem cor13_false (hI : LongestChainBoxInput) : ¬ Cor13LevelSetStmt.{u} :=
  Prop43Refutation.not_cor13LevelSetStmt hI

/-! ## Section 2 -/

/-- **Proposition 2.1** (`prop:dpp`): proved. -/
theorem prop21_final : Prop21DPPStmt := prop21_of_thm21 thm21

/-- **Theorem 2.1** (`thm:cone_efficient`): proved for compact `A`, without citation. -/
theorem thm21_final : Thm21DurierStmt := thm21

/-- **Corollary 2.1** (`cor:-constrained-convex-hull`): proved. -/
theorem cor21_final : Cor21Stmt := cor21_of_thm21 thm21 prop23

/-- **Corollary 2.2**: proved (the closed identity `𝒫(A) = conv(A)`). -/
theorem cor22_final : Cor22ThisseStmt := cor22

/-- **Proposition 2.2** (`prop:formula_thing`): proved. -/
theorem prop22_final : Prop22Stmt := prop22

/-- **Proposition 2.3** (`prop:key-duality`): proved. -/
theorem prop23_final : Prop23KeyDualityStmt := prop23

/-- **Proposition 2.4** (`prop:noncoercive`): proved. -/
theorem prop24_final : Prop24NoncoerciveStmt := prop24

/-- **Lemma 2.2** (`lemma:local-boundedness`): proved as printed. -/
theorem lemma22_final : Lemma22LocalBoundednessStmt := lemma22LocalBoundedness

/-- Support statement of Lemma 2.2 (the angle bound `θ₀` used in the proof of Proposition 2.5): proved. -/
theorem lemma22Corrected_final : Lemma22LocalBoundednessCorrectedStmt := lemma22LocalBoundednessCorrected

/-- **Proposition 2.5** (`prop:hj-finite-set`): proved. -/
theorem prop25_final : Prop25Stmt := prop25

/-- **Proposition 2.6**: proved. -/
theorem prop26_final : Prop26ContinuityStmt := prop26

/-- **Lemma 2.3 support** (`lemma:affine-invariance`), corrected form (norm `φ ∘ L⁻¹`): proved. -/
theorem lemma23_final : Lemma23AffineInvarianceStmt := lemma23

/-- **Lemma 2.3 as printed** is false (`ℓ¹` norm, `L = (2x₁ - x₂, x₁ + 2x₂)`, `A = {(±1, ±2)}`). -/
theorem lemma23Printed_false : ¬ Lemma23AffineInvariancePrintedStmt :=
  Lemma23Counterexample.not_lemma23AffineInvariancePrintedStmt

/-- **Corollary 2.3 support** (`cor:affine_invariance`), corrected form: proved. -/
theorem cor23_final : Cor23AffineStmt := cor23

/-- **Corollary 2.3 as printed** is false (same example as Lemma 2.3). -/
theorem cor23Printed_false : ¬ Cor23AffinePrintedStmt := Lemma23Counterexample.not_cor23AffinePrintedStmt

/-! ## Section 3 -/

/-- **Proposition 3.1** (`prop:longest-chain-convergence`): from `LongestChainBoxInput`. -/
theorem prop31_final (hI : LongestChainBoxInput) : Prop31LongestChainStmt.{u} := prop31_of_input hI

/-- **Proposition 3.2** (`prop:nds-consistency`): from `LongestChainBoxInput` (through Proposition 3.1). -/
theorem prop32_final (hI : LongestChainBoxInput) : Prop32NDSConsistencyStmt.{u} := prop32 hI

/-- **Lemma 3.1 support** (`lemma:nds-change-of-variables`), corrected form (Borel `A`, the corrected
intensity): proved. -/
theorem lemma31Corrected_final : Lemma31NDSChangeOfVariablesCorrectedStmt.{u, u'} := lemma31Corrected

/-- **Lemma 3.1 as printed** (finite `A`): proved; both laws are the Dirac mass at `0`, since the Poisson process a.s.
misses a finite set. -/
theorem lemma31_final : Lemma31NDSChangeOfVariablesStmt.{u, u'} := lemma31

/-! ## Section 4 -/

/-- **Proposition 4.1** (`prop:compare_to_nds`): proved. -/
theorem prop41_final : Prop41CompareToNDSStmt := prop41 thm21

/-- **Proposition 4.2** (`prop:basic_boundary_condition`): proved. -/
theorem prop42_final : Prop42BasicBoundaryStmt := prop42

/-- **Lemma 4.1** (`lemma:convexity-and-efficient`): proved. -/
theorem lemma41_final : Lemma41ConvexEfficientStmt := lemma41 thm21

/-- **Lemma 4.2** (`lemma:l-inf-estimate`): from `LongestChainBoxInput` (Propositions 4.1, 3.1). -/
theorem lemma42_final (hI : LongestChainBoxInput) : Lemma42LInfEstimateStmt.{u} :=
  lemma42_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)

/-- **Lemma 4.3 support** (`lemma:boundary-continuity`), corrected form (threshold depending on `δ`): from
`LongestChainBoxInput` (Propositions 4.1, 3.1). The printed form `Lemma43BoundaryContinuityStmt` is false, see
`lemma43Printed_false`. -/
theorem lemma43Corrected_final (hI : LongestChainBoxInput) :
    Lemma43BoundaryContinuityCorrectedStmt.{u} :=
  lemma43Corrected_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)

/-- **Lemma 4.3 as printed is false**: for `φ = ℓ¹`, `U = (-1, 1)²`, `f ≡ 1`, `x₀ = (0, 1)`, no constant
`A` gives `sup_{B(x₀,δ)} u_n ≤ A (sup_U f)^{1/2} √(δ n)` almost surely for all large `n` uniformly in `δ`
(`not_lemma43BoundaryContinuityStmt`, with `δ = c/n`). -/
theorem lemma43Printed_false : ¬ Lemma43BoundaryContinuityStmt.{u} := not_lemma43BoundaryContinuityStmt

/-- **Proposition 4.3 is false as stated** (`prop:subsolution`): for `φ = ℓ¹`, `U = (-20, 20)²` and the continuous admissible density
`density λ` (`ParetoPeeling.Steps.Sec4.Prop43Refutation`), almost surely the upper half-relaxed limit `u^*` is not a
viscosity subsolution of `H̄_φ(Du) = f` in `U`. The printed proof fails at the localization step (`u^* ≤ ψ` on `x - Q_p`): there the wall below `x` is higher than the test function. From `LongestChainBoxInput`
(Proposition 3.1 for strict anti-diagonal chains); wall heights from Lemma 7.4.
`Prop43Refutation.not_prop43SubsolutionStmt` (`ParetoPeeling.Proofs.Sec4.Prop43Refutation`). -/
theorem prop43_false (hI : LongestChainBoxInput) : ¬ Prop43SubsolutionStmt.{u} :=
  Prop43Refutation.not_prop43SubsolutionStmt hI

/-- **Proposition 4.3, conditional support**: the subsolution conclusion holds under the backward-cone drop
hypothesis, from `LongestChainBoxInput` (`ParetoPeeling.Steps.Sec4.Prop43Conditional`). -/
theorem prop43Conditional_final (hI : LongestChainBoxInput) : Prop43ConditionalStmt.{u} :=
  prop43Conditional hI

/-- **Proposition 4.4** (`prop:supersolution`): from `LongestChainBoxInput` (through Proposition 6.1);
Lemmas 7.1, 7.2 (attained form, from Lemma 7.6), 7.3 and Proposition 7.1 proved. -/
theorem prop44_final (hI : LongestChainBoxInput) : Prop44SupersolutionStmt.{u} :=
  prop44_of_prop61_lemmas (prop61 hI) (lemma71 (lemma62 thm21) thm21) (lemma72Exists lemma76) lemma73

/-- **Lemma 4.4** (`lemma:comparison-principle`): proved. -/
theorem lemma44_final : Lemma44ComparisonStmt := lemma44_comparison

/-- **Proposition 4.5** (`prop:polyhedral-compatibility`): proved. -/
theorem prop45_final : Prop45PolyhedralCompatibleStmt := prop45 thm21

/-- **Proposition 4.6** (`prop:counterexample`): proved. -/
theorem prop46_final : Prop46CounterexampleStmt := prop46

/-! ## Section 6 -/

/-- **Proposition 6.1** (`prop:conditional-supersolution`): from `LongestChainBoxInput` (through
Proposition 3.1). -/
theorem prop61_final (hI : LongestChainBoxInput) : Prop61ConditionalSupersolutionStmt.{u} := prop61 hI

/-- **Lemma 6.1** (`lemma:legendre-convex`): proved. -/
theorem lemma61_final : Lemma61LegendreConvexStmt := lemma61

/-- **Lemma 6.2** (`lemma:cone-reduction`): proved. -/
theorem lemma62_final : Lemma62ConeReductionStmt := lemma62 thm21

/-- **Lemma 6.3 support** (`lemma:force-peel`), corrected form (strict chains in the open rectangle): proved.
The printed statement is refuted by `lemma63Printed_false` using a finite `ℓ¹` configuration. -/
theorem lemma63Corrected_final : Lemma63ForcePeelCorrectedStmt := lemma63Corrected thm21

/-- **Lemma 6.3 as printed** is false (finite `ℓ¹` configuration). -/
theorem lemma63Printed_false : ¬ Lemma63ForcePeelStmt := not_lemma63ForcePeelStmt

/-- Evidence against the printed Lemma 6.3: its conclusion fails at `z = x` for `x ∈ A`, `u_A(x) < ∞`. -/
theorem lemma63Printed_conclusion_false {φ : PlanarNorm} {A : Set Plane} {x : Plane} (hx : x ∈ A)
    (hfin : height φ A x ≠ ⊤) : ¬ height φ A x + longestChain (rect x x ∩ A) ≤ height φ A x :=
  not_lemma63_conclusion_of_mem hx hfin

/-! ## Section 7 -/

/-- **Proposition 7.1** (`prop:degenerate-directions`): proved (from Lemmas 7.1, 7.2 attained form,
7.3). -/
theorem prop71_final : Prop71DegenerateDirectionsStmt.{u} :=
  prop71_of_lemmas (lemma71 (lemma62 thm21) thm21) (lemma72Exists lemma76) lemma73

/-- **Lemma 7.1** (`lemma:degenerate-directions-dual-1`): proved (from Lemma 6.2 and Theorem 2.1). A
second, independent route derives it from the printed Lemma 7.5 (`lemma71_of_lemma75`,
`ParetoPeeling.Proofs.Sec7.DualOne`). -/
theorem lemma71_final : Lemma71DualOneStmt.{u} := lemma71 (lemma62 thm21) thm21

/-- **Lemma 7.2** (`lemma:degenerate-directions-dual-2`), as printed: proved (from Lemma 7.6). -/
theorem lemma72_final : Lemma72DualTwoStmt.{u} := lemma72 lemma76

/-- Support statement of Lemma 7.2: its attained form `Lemma72DualTwoExistsStmt` (some `p ∈ 𝒩*` with
`⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0`), the form Proposition 7.1 uses: proved (from Lemma 7.6). -/
theorem lemma72Exists_final : Lemma72DualTwoExistsStmt.{u} := lemma72Exists lemma76

/-- **Lemma 7.3** (`lemma:degenerate-directions-nonzero`): proved. -/
theorem lemma73_final : Lemma73NonzeroStmt.{u} := lemma73

/-- **Lemma 7.4** (`lemma:box-growth`): proved. -/
theorem lemma74_final : Lemma74BoxGrowthStmt.{u} := lemma74 (lemma62 thm21) thm21

/-- **Proposition 7.2** (`prop:LLN`): proved. -/
theorem prop72_final : Prop72LLNStmt.{u} := prop72

/-- **Lemma 7.5** (`lemma:unidirectional-growth`): proved (from Lemma 6.2 and Theorem 2.1). -/
theorem lemma75_final : Lemma75UnidirectionalGrowthStmt.{u} := lemma75 (lemma62 thm21) thm21

/-- **Lemma 7.6** (`lemma:reduced-planar-growth`): proved. -/
theorem lemma76_final : Lemma76ReducedPlanarGrowthStmt.{u} := lemma76

/-- **Proposition 7.3** (`prop:special-pareto`): proved. -/
theorem prop73_final : Prop73SpecialParetoStmt := prop73 thm21

/-- **Lemma 7.7** (`lemma:special-planar-growth`): proved. -/
theorem lemma77_final : Lemma77SpecialPlanarGrowthStmt.{u} := lemma77

/-- **Proposition 7.4**: proved. -/
theorem prop74_final : Prop74BasicGeneralityStmt := prop74

/-- **Proposition 7.5** (`prop:epsilon-choice`): proved. -/
theorem prop75_final : Prop75EpsilonChoiceStmt := prop75

/-- **Proposition 7.6**: proved. -/
theorem prop76_final : Prop76ConvexityStmt := prop76

/-- **Lemma 7.8** (`lemma:limiting-direction-part`): proved. -/
theorem lemma78_final : Lemma78LimitingDirectionStmt := lemma78

/-- **Lemma 7.9** (`lemma:convex-thing`): proved. -/
theorem lemma79_final : Lemma79ConvexThingStmt := lemma79

/-! ## Section 8 -/

/-- **Theorem 8.1** (as printed): refuted in dimension 3: the thin-domain
viscosity profile and Poisson shell growth contradict the asserted convergence. The replacement is proved as
`thm81Replacement_unconditional` (ParetoPeeling/Proofs/Thm81/ReplacementFinal.lean). -/
theorem thm81_false : ¬ Thm81LInfConvergenceStmt.{0} :=
  Thm81.not_thm81LInfConvergenceStmt

/-- **Theorem 8.2** (`theorem:convergence-to-convex-hull`): proved (from Theorem 2.1, no citation). -/
theorem thm82_final : Thm82ConvexHullStmt := thm82

/-! ## Theorem 1.1 and coincidence cases -/

/-- **Theorem 1.1.** The least bounded, nonnegative, lower semicontinuous
viscosity supersolution in `U` that vanishes outside `U` and has the
finite-witness property exists, is continuous and positive in `U`, and is the
almost sure uniform limit on `closure U` for every coupling of the prescribed
Poisson clouds. The proof uses `LongestChainBoxInput`. -/
theorem thm11General_final (hI : LongestChainBoxInput) : Thm11GeneralStmt.{u} := thm11General hI

/-- **Theorem Q** (SUPPORT; `Steps/Corrected/GeneralIdentification.lean`): a viscosity
solution `w` of the Dirichlet problem for `H̄_φ(Du) = f` whose positive superlevel sets in `closure U` are convex is
the least finite-witness supersolution `V` of Theorem 1.1 on `closure U`, it is the unique Dirichlet solution there, and the rescaled
heights converge to it. From `LongestChainBoxInput`. -/
theorem thm11QuasiconcaveIdentified_final (hI : LongestChainBoxInput) :
    Thm11QuasiconcaveIdentifiedStmt.{u} :=
  thm11QuasiconcaveIdentified hI

/-- **Theorem I** (SUPPORT; from Theorem Q): as Theorem Q, for a locally semiconcave Dirichlet
solution with convex positive superlevel sets. From `LongestChainBoxInput`. -/
theorem thm11Identified_final (hI : LongestChainBoxInput) : Thm11IdentifiedStmt.{u} := thm11Identified hI

/-- **Corollary 1.3, corrected, from the conclusion of Theorem 1.1 for fixed data** (SUPPORT;
`Proofs/Corrected/Cor13Transfer.lean`). Proved outright. -/
theorem cor13Corrected_of_conclusion_final {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hf : IsAdmissibleDensity U f)
    (h : Thm11ConclusionFor.{u} φ U f) : Cor13CorrectedFor.{u} φ U f :=
  cor13Corrected_of_conclusion hU hUb hPE hf h

/-- **Corollary 1.3, corrected, in the quasiconcave class (Theorem Q)** (SUPPORT), for the Dirichlet solution
`w` itself. From `LongestChainBoxInput`. -/
theorem cor13CorrectedWith_quasiconcave_final (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f w : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Cor13CorrectedWith.{u} φ U f w :=
  cor13CorrectedWith_quasiconcave hI hφ hU hUb hPE hcomp hf hw hconv

/-- **Corollary 1.3, corrected, in the locally semiconcave class (Theorem I)** (SUPPORT), for the Dirichlet
solution `w` itself. From `LongestChainBoxInput`. -/
theorem cor13CorrectedWith_identified_final (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f w : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w) (hsc : IsLocallySemiconcaveOn U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Cor13CorrectedWith.{u} φ U f w :=
  cor13CorrectedWith_identified hI hφ hU hUb hPE hcomp hf hw hsc hconv

/-- **Corollary 1.3, corrected, for constant density on a nonempty convex domain (Theorem A)** (SUPPORT).
From `LongestChainBoxInput`. -/
theorem cor13CorrectedFor_constantConvex_final (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hne : U.Nonempty) (hcv : Convex ℝ U) (hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) :
    Cor13CorrectedFor.{u} φ U f :=
  cor13CorrectedFor_constantConvex hI hφ hU hUb hPE hcomp hf hne hcv hc

/-- **Corollary 1.3, corrected, for norms whose corner set is one opposite pair (Theorem H)** (SUPPORT).
From `LongestChainBoxInput`. -/
theorem cor13CorrectedFor_onePair_final (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hpair : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p})
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U)
    (hf : IsAdmissibleDensity U f) : Cor13CorrectedFor.{u} φ U f :=
  cor13CorrectedFor_onePair hI hφ hpair hU hUb hPE hcomp hf

/-- **Theorem A** (SUPPORT): for constant density on a nonempty convex domain
the Dirichlet problem for `H̄_φ(Du) = f` has a viscosity solution, unique on `closure U`, and the rescaled heights
converge to it almost surely, uniformly on `closure U`, for every coupling. From `LongestChainBoxInput`. -/
theorem thm11ConstantConvex_final (hI : LongestChainBoxInput) : Thm11ConstantConvexStmt.{u} :=
  thm11ConstantConvex hI

/-- **Theorem A, formula** (SUPPORT): the Dirichlet solution of Theorem A is the
support-function envelope `constantConvexEnvelope φ U c` on `closure U`. Proved outright. -/
theorem thm11ConstantConvexFormula_final : Thm11ConstantConvexFormulaStmt := thm11ConstantConvexFormula

/-- **Theorem A, hypothesis example** (SUPPORT; `Proofs/Corrected/ConstantConvexFormula.lean`): `ℓ¹`, the open square and unit density satisfy every
hypothesis of Theorem A, so it is not vacuous. -/
theorem thm11ConstantConvex_hypotheses_final :
    Lemma23Counterexample.ellOne.HasBoundaryFacet ∧ IsOpen openSquare ∧
    Bornology.IsBounded openSquare ∧
    IsParetoEfficient Lemma23Counterexample.ellOne openSquare ∧
    IsCompatible Lemma23Counterexample.ellOne openSquare ∧
    IsAdmissibleDensity openSquare (fun _ => 1) ∧ openSquare.Nonempty ∧
    Convex ℝ openSquare ∧ (∃ c : ℝ, 0 < c ∧ ∀ x ∈ openSquare, (1 : ℝ) = c) :=
  constantConvex_ellOne_openSquare_hypotheses

/-- **Theorem H** (SUPPORT; `Proofs/Corrected/OnePairConvergence.lean`): the printed Dirichlet conclusion holds when the
corner set of `φ` is a single opposite pair `{p, -p}`. From `LongestChainBoxInput`. -/
theorem thm11OnePair_final (hI : LongestChainBoxInput) : Thm11OnePairStmt.{u} := thm11OnePair hI

/-- **Theorem H, hypothesis example** (SUPPORT; `Proofs/Corrected/ConstantConvexFormula.lean`): the norm of Proposition 4.6, the open diamond and
unit density satisfy every hypothesis of Theorem H, with a nonempty domain. -/
theorem thm11OnePair_hypotheses_final :
    counterexampleNorm.HasBoundaryFacet ∧
    (∃ p ∈ counterexampleNorm.cornerSet, counterexampleNorm.cornerSet = {p, -p}) ∧
    IsOpen onePairDiamond ∧ Bornology.IsBounded onePairDiamond ∧
    IsParetoEfficient counterexampleNorm onePairDiamond ∧
    IsCompatible counterexampleNorm onePairDiamond ∧
    IsAdmissibleDensity onePairDiamond (fun _ => 1) ∧ onePairDiamond.Nonempty :=
  onePair_stripNorm_diamond_hypotheses

/-- **Theorem R** (SUPPORT; density corollary of Theorem G;
`Proofs/Corrected/InverseRootExistence.lean`, via Perron's method and the quasiconcave majorant): on a nonempty
bounded open convex compatible domain, for an admissible density `f` with `x ↦ (√(f x))⁻¹` convex on `U`, the
Dirichlet problem for `H̄_φ(Du) = f` has a viscosity solution `w` with convex positive superlevel sets, unique on
`closure U`, and the rescaled heights converge to it. From `LongestChainBoxInput`. -/
theorem thm11InverseRootConvex_final (hI : LongestChainBoxInput) : Thm11InverseRootConvexStmt.{u} :=
  thm11InverseRootConvex hI

/-- **Theorem J** (SUPPORT; density corollary of Theorem G; via Theorem Q,
`Proofs/Corrected/CorollaryJ.lean`): for the support envelope `V` of a nonempty bounded open convex compatible
domain and a bounded positive continuous `F` on `(0, sup V]`, the density `f = F ∘ V` has the Dirichlet viscosity
solution `w = ∫₀^V √F`, unique on `closure U`, and the rescaled heights converge to it. From `LongestChainBoxInput`. -/
theorem thm11LevelDensity_final (hI : LongestChainBoxInput) : Thm11LevelDensityStmt.{u} :=
  thm11LevelDensity hI

end ParetoPeeling
