import ParetoPeeling.Steps.Sec1.Thm11

/-!
# Proposition 4.3 and Theorem 1.1 under a backward-cone drop of `u^*` (conditional versions)

Proposition 4.3 (`prop:subsolution`) and
Theorem 1.1 (`theorem:pareto-convergence`) are false as printed (`Prop43Refutation.not_prop43SubsolutionStmt`,
`Prop43Refutation.not_thm11ParetoConvergenceStmt`). The printed proof fails at its localization
step: "By varying `ψ` away from 0, assume `ψ` is strictly increasing with respect to the partial
order induced by `Q_p` and `u^*(z) ≤ ψ(z)` for all `z ∈ -Q_p`", whence `A_n ⊆ A ⊆ B(0, Cε)`. A test function touching
`u^*` from above only near `x₀` gives no control of `u^*` on the far part of the backward cone `x₀ - Q_p`, and for the
data of `ParetoPeeling.Steps.Sec4.Prop43Refutation` the wall below the kink point is higher than the test function there.

Both results have conditional versions: the
printed argument goes through at every touching point at which `u^*` drops strictly along the relevant backward cones.
This file states them; the proofs are in `ParetoPeeling.Proofs.Sec4.Prop43Conditional`.

* `BackwardConeDrop φ u x₀ p`: `u(z) < u(x₀)` for every `z ∈ (x₀ - Q_p) \ {x₀}`.
* `HasBackwardConeDrops φ U u`: the drop holds at every touching point `(x₀, ψ)`, `x₀ ∈ U`, for every `p ∈ 𝒩*` with
  `⟨Dψ(x₀), v_p⟩ > 0` and `⟨Dψ(x₀), w_p⟩ > 0` (the cones used by the printed proof).
* `Prop43ConditionalStmt`: Proposition 4.3 with the subsolution test restricted to the touching points at which
  `u^*` has these drops.
* `Thm11ConditionalStmt`: Theorem 1.1 under the extra hypothesis that, almost surely, `u^*` has these drops.
* `thm11Conditional_of_steps`: the printed reduction of Theorem 1.1 with the conditional
  subsolution property in place of Proposition 4.3.

**Choice of the form of the drop.** The drop is required pointwise and strictly on
the whole backward cone in `ℝ²` (not intersected with `U` or `Ū`): `u^*` is defined on all of `ℝ²`
(eq. `eq:upper-half-relaxed`) and is upper semicontinuous there, so on each compact piece
`(x₀ - Q_p) ∩ {r ≤ |z - x₀| ≤ R}` its maximum is attained and the drop is uniform, `sup u^* ≤ u^*(x₀) - γ` with
`γ = γ(r, R) > 0`; this uniform form, on the bounded region containing the data, is what the proof uses (it replaces
"`u^* ≤ ψ` on `-Q_p`"). Under the hypotheses of Theorem 1.1 (`U` Pareto efficient and compatible),
`u^* = 0` off `U` (Proposition 4.2 and Lemma 4.3), so at points with `u^*(x₀) > 0` the drop on the whole cone is the
drop on `(x₀ - Q_p) ∩ U`.

**Choice of the cones.** The printed proof reflects ("by possibly reflecting") to the `p` with
`min(⟨Dψ(x₀), v_p⟩, ⟨Dψ(x₀), w_p⟩) > 0`. Since `Q_{-p} = -Q_p` and `(v_{-p}, w_{-p}) = (-v_p, -w_p)`
(`PlanarNorm.flatW_neg_and_flatV_neg`), every `p` with `⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ > 0` is such a `p` or its negative,
and both give the same term of `H̄_φ`. The drop is required only for the `p` with both products positive: for the
other one the backward cone `x₀ - Q_{-p} = x₀ + Q_p` points uphill for `ψ`, where a drop of `u^*` is not to be
expected (e.g. it fails for every quasi-concave `u^*` at a point where `ψ` is not locally maximal).
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling

universe u

/-! ## The drop hypothesis -/

/-- **Backward-cone drop** of `u : ℝ² → ℝ ∪ {±∞}` at `x₀` in the direction of the flat cone `Q_p`
(`PlanarNorm.flatCone`, eq. `eq:normball-flat-cones`): `u(z) < u(x₀)` for every `z ∈ (x₀ - Q_p) \ {x₀}`.

This is the hypothesis of the conditional repair of Proposition 4.3: for the relevant `p`, the supremum of `u^*` over
`(x₀ - Q_p) \ B(x₀, r)` is `< u^*(x₀)` (strict drop; by upper semicontinuity it is then uniform). It replaces the localization "`u^*(z) ≤ ψ(z)` for all `z ∈ -Q_p`" of the printed proof,
which is false in general (`ParetoPeeling.Steps.Sec4.Prop43Refutation`). For the upper
semicontinuous `u = u^*` the pointwise strict drop is equivalent to the uniform drop on every compact piece
`(x₀ - Q_p) ∩ {r ≤ |z - x₀| ≤ R}`, `r > 0` (the maximum of `u^*` there is attained); see the module docstring for the
choice of the whole cone as domain. It holds when `u` is quasi-concave and `ψ` touches `u` from above at `x₀` with
`⟨Dψ(x₀), v_p⟩ > 0`, `⟨Dψ(x₀), w_p⟩ > 0`: the convex superlevel set `{u ≥ u(x₀)}` then lies in the half-plane
`{⟨Dψ(x₀), z - x₀⟩ ≥ 0}`, which meets `x₀ - Q_p` only at `x₀`. -/
def BackwardConeDrop (φ : PlanarNorm) (u : Plane → EReal) (x₀ p : Plane) : Prop :=
  ∀ q ∈ φ.flatCone p, q ≠ 0 → u (x₀ - q) < u x₀

/-- `u` **has the backward-cone drops** needed by the subsolution argument in `U`: at every `x₀ ∈ U` and every smooth
`ψ` touching `u` from above at `x₀` (Definition 4.1(i)), `u` has the backward-cone drop (`BackwardConeDrop`) at `x₀`
for every `p ∈ 𝒩*` with `⟨Dψ(x₀), v_p⟩ > 0` and `⟨Dψ(x₀), w_p⟩ > 0` (the cones of the paper, after the reflection). This is a hypothesis on the limit `u^*`, not on the data. -/
def HasBackwardConeDrops (φ : PlanarNorm) (U : Set Plane) (u : Plane → EReal) : Prop :=
  ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ → TouchesFromAboveEReal ψ u x₀ →
    ∀ p ∈ φ.cornerSet, 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ →
      BackwardConeDrop φ u x₀ p

/-! ## The conditional statements -/

/-- **Proposition 4.3, conditional form** (`prop:subsolution`
with the localization supplied by a hypothesis): on an event of probability 1, the upper half-relaxed
limit `u^*` is upper semicontinuous in `U`, and `H̄_φ(Dψ(x₀)) ≤ f(x₀)` for every `x₀ ∈ U` and every smooth `ψ`
touching `u^*` from above at `x₀` such that `u^*` has the backward-cone drop (`BackwardConeDrop`) at `x₀` for every
`p ∈ 𝒩*` with `⟨Dψ(x₀), v_p⟩ > 0` and `⟨Dψ(x₀), w_p⟩ > 0`.

Every other binder is that of `Prop43SubsolutionStmt` (which is false: `Prop43Refutation.not_prop43SubsolutionStmt`);
the conclusion is the subsolution property `IsViscositySubsolutionEReal` with the test restricted to these touching
points. The event is uniform in `x₀`, `ψ` (quantified inside `∀ᵐ ω`). -/
def Prop43ConditionalStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U →
    IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, UpperSemicontinuousOn (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) U ∧
        ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
          TouchesFromAboveEReal ψ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
          (∀ p ∈ φ.cornerSet, 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ →
            BackwardConeDrop φ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ p) →
          φ.effHamiltonian (gradient ψ x₀) ≤ f x₀

/-- **Theorem 1.1, conditional form** (`theorem:pareto-convergence`):
under the hypotheses of
Theorem 1.1 and the extra hypothesis that, for every probability space and every sequence `X_n` of Poisson processes
of intensity `n f` in `U`, almost surely the upper half-relaxed limit `u^*` has the backward-cone drops of the
subsolution argument in `U` (`HasBackwardConeDrops`), the printed conclusion holds: eq. `eq:eikonal` has a viscosity
solution `ū`, unique on `Ū`, and almost surely `ū_n → ū` uniformly in `Ū`.

The extra hypothesis is exactly what the conditional Proposition 4.3 (`Prop43ConditionalStmt`) needs to give the full
subsolution property; it bears on the limit, not on the data. It is not vacuous: it holds as soon as `u^*` is
quasi-concave (convex superlevel sets, e.g. a quasi-concave limit on a convex `U`; see `BackwardConeDrop`), and the
proof shows that it then forces `u^* = u_* = ū`. The data of `ParetoPeeling.Steps.Sec4.Prop43Refutation` (`φ = ℓ¹`,
`U = (-20, 20)²`, the density `Prop43Refutation.density λ`) violate it: at its kink point the wall below the point is higher than the test
function, so `u^*` does not drop along the backward cone. No hypothesis on the data alone (constant `f`, convex `U`)
is known to imply it (open). The statement is `Thm11ParetoConvergenceStmt` with this hypothesis
added before the existence claim (the existence of `ū` is proved from one realization of the processes). -/
def Thm11ConditionalStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, HasBackwardConeDrops φ U (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω))) →
    ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
      (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U u → EqOn u ū (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

/-! ## The reduction of Theorem 1.1 -/

/-- The conditional subsolution property and the drops give the full subsolution property
(Definition 4.1(i), `IsViscositySubsolutionEReal`). -/
lemma isViscositySubsolutionEReal_of_hasBackwardConeDrops {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    {w : Plane → EReal} (hsub : UpperSemicontinuousOn w U ∧
      ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ → TouchesFromAboveEReal ψ w x₀ →
        (∀ p ∈ φ.cornerSet, 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ →
          BackwardConeDrop φ w x₀ p) →
        φ.effHamiltonian (gradient ψ x₀) ≤ f x₀)
    (hdrop : HasBackwardConeDrops φ U w) : IsViscositySubsolutionEReal φ.effHamiltonian f U w :=
  ⟨hsub.1, fun x₀ hx₀ ψ hψ ht => hsub.2 x₀ hx₀ ψ hψ ht (hdrop x₀ hx₀ ψ hψ ht)⟩

/-- **Almost-sure part of the conditional Theorem 1.1**, from Lemmas 4.2, 4.3 (corrected
form), 4.4, Proposition 4.4 and the conditional Proposition 4.3: if almost surely `u^*` has the backward-cone drops,
then on an event of probability 1 the rescaled height functions converge uniformly in `Ū` to a viscosity solution of
eq. `eq:eikonal`. -/
theorem ae_exists_isViscositySolutionDirichlet_tendstoUniformlyOn_of_drops (h42 : Lemma42LInfEstimateStmt.{u})
    (h43 : Lemma43BoundaryContinuityCorrectedStmt.{u}) (hP43c : Prop43ConditionalStmt.{u})
    (hP44 : Prop44SupersolutionStmt.{u}) (h44 : Lemma44ComparisonStmt) {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane)
    (hX : ∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x))
    (hdrop : ∀ᵐ ω ∂P, HasBackwardConeDrops φ U (upperHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω))) :
    ∀ᵐ ω ∂P, ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
      TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U) := by
  obtain ⟨C, -, hC⟩ := h42 φ U f hφ hU hUb hf
  obtain ⟨A, -, hA⟩ := h43 φ U hUb hU hPE hcomp
  filter_upwards [hC Ω P X hX, hA f hf Ω P X hX, hP43c φ U f hU hUb hf Ω P X hX,
    hP44 φ U f hφ hU hUb hf Ω P X hX, hdrop] with ω h1 h2 h3 h4 h5
  exact exists_isViscositySolutionDirichlet_tendstoUniformlyOn h44 hU hUb hf
    (fun n _ y => rescaledHeight_nonneg φ n (X n ω) y) h1 h2.2
    (isViscositySubsolutionEReal_of_hasBackwardConeDrops h3 h5) h4

/-- **Theorem 1.1, conditional form** (`Thm11ConditionalStmt`), from its steps, by the printed proof:
Lemma 4.2, Lemma 4.3 (corrected form), the conditional Proposition 4.3, Proposition 4.4, Lemma 4.4 and the
existence of the random model. As in `thm11_of_steps`, `ū` is the common value `u^* = u_*` for one realization; the
drop hypothesis is used for that realization and for every other one. -/
theorem thm11Conditional_of_steps (hPois : Thm11PoissonRealizationStep.{u}) (h42 : Lemma42LInfEstimateStmt.{u})
    (h43 : Lemma43BoundaryContinuityCorrectedStmt.{u}) (hP43c : Prop43ConditionalStmt.{u})
    (hP44 : Prop44SupersolutionStmt.{u}) (h44 : Lemma44ComparisonStmt) : Thm11ConditionalStmt.{u} := by
  intro φ U f hφ hU hUb hPE hcomp hf hdrop
  obtain ⟨Ω₀, _, P₀, _, X₀, hX₀⟩ := hPois U f hU hUb hf
  haveI : (ae P₀).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P₀)
  obtain ⟨-, ū, hū, -⟩ := (ae_exists_isViscositySolutionDirichlet_tendstoUniformlyOn_of_drops h42 h43 hP43c hP44
    h44 hφ hU hUb hPE hcomp hf Ω₀ P₀ X₀ hX₀ (hdrop Ω₀ P₀ X₀ hX₀)).exists
  refine ⟨ū, hū, fun u' hu' => eqOn_closure_of_isViscositySolutionDirichlet h44 hU hUb hf hu' hū, ?_⟩
  intro Ω _ P _ X hX
  filter_upwards [ae_exists_isViscositySolutionDirichlet_tendstoUniformlyOn_of_drops h42 h43 hP43c hP44 h44 hφ hU
    hUb hPE hcomp hf Ω P X hX (hdrop Ω P X hX)] with ω hω
  obtain ⟨ū', hū', hconv⟩ := hω
  exact hconv.congr_right (eqOn_closure_of_isViscositySolutionDirichlet h44 hU hUb hf hū' hū)

end ParetoPeeling
