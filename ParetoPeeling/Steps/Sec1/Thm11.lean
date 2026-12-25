import ParetoPeeling.Statements.Section1
import ParetoPeeling.Statements.Section4
import ParetoPeeling.Infra.HalfRelaxed

/-! # Reduction of Theorem 1.1 (`theorem:pareto-convergence`) to Section 4

The proof of Theorem 1.1 combines the results of Section 4:
Lemma 4.2 (`Lemma42LInfEstimateStmt`, the `L^∞` bound), Lemma 4.3 (`Lemma43BoundaryContinuityCorrectedStmt`,
`u^* = u_* = 0` on `∂U`), Propositions 4.3 and 4.4 (`Prop43SubsolutionStmt`, `Prop44SupersolutionStmt`) and the
comparison principle Lemma 4.4 (`Lemma44ComparisonStmt`), with the standard facts on half-relaxed limits of
`ParetoPeeling.Infra.HalfRelaxed`.

* `exists_isViscositySolutionDirichlet_tendstoUniformlyOn` (pathwise): for a sequence `(u_n)` with
  `u_n ≥ 0`, `limsup_n sup_{ℝ²} u_n ≤ C`, `u^* = u_* = 0` on `∂U`, `u^*` an (`EReal`) subsolution and `u_*` an
  (`EReal`) supersolution in `U`, the common value `ū = u^* = u_*` on `Ū` is a viscosity solution of eq. `eq:eikonal`
  and `u_n → ū` uniformly on `Ū`.
* `eqOn_closure_of_isViscositySolutionDirichlet` ("Lemma 4.4 already implies [...] it is unique"): two
  viscosity solutions of eq. `eq:eikonal` agree on `Ū`.
* `ae_exists_isViscositySolutionDirichlet_tendstoUniformlyOn`: the pathwise statement holds almost surely, for every
  probability space and every sequence of Poisson processes `X_{nf}`.
* `thm11_of_steps`: Theorem 1.1, `Thm11ParetoConvergenceStmt`.

**The statements fit together** without change: Propositions 4.3 and 4.4 give `EReal` sub- and supersolutions
in `U`, Lemma 4.4 needs real ones, semicontinuous on `Ū`. The bridge is that `0 ≤ u_* ≤ u^* ≤ C` (`ū_n ≥ 0`, Lemma
4.2), so both half-relaxed limits are real-valued; they are semicontinuous on all of `ℝ²` (Infra), hence on `Ū`.
Lemma 4.3 is used only through its second conclusion (`u^* = u_* = 0` on `∂U`), identical in the printed and the
corrected form (`Lemma43BoundaryContinuityCorrectedStmt`), so the corrected form suffices. The hypotheses of Lemma 4.4
on `f` (`f > 0` and continuous in `U`) are part of `IsAdmissibleDensity`.

**A further input: existence of the random model** (`Thm11PoissonRealizationStep`). Theorem 1.1 asserts the existence
of a viscosity solution `ū` of eq. `eq:eikonal`, and the paper obtains it as the common value `u^* = u_*` for a
realization of the processes `X_{nf}` ("this function, call it `ū`, is the unique viscosity solution").
This needs one probability space carrying, for every `n`, a Poisson process of intensity `n f` in `U`, which the paper
takes for granted (citing Kingman). Without it the almost-sure part of Theorem 1.1 is the statement
`ae_exists_isViscositySolutionDirichlet_tendstoUniformlyOn`, but the existence of `ū` does not follow. The step is
stated in `Thm11PoissonRealizationStep` and is a hypothesis of `thm11_of_steps`.
-/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling

universe u

/-! ## The existence of the random model -/

/-- **Step of Theorem 1.1** (the random model, "we model our random data via a Poisson process
[Kingman], `X_{nf}`, of intensity `nf` in an open set `U`" for the existence of `ū`): for `U`
bounded and open and `f` admissible, there are a probability space `(Ω, P)` in `Type u` and random sets
`X_n : Ω → Set ℝ²` such that each `X_n` is a Poisson point process of mean measure `n f(x) dx` on `U`
(`poissonIntensity U (n f)`). No coupling between different `n` is required (independent processes would do).

This is Kingman's existence theorem for Poisson processes with a finite, non-atomic mean measure (Kingman, *Poisson
processes*, 1993, Chapter 2): a Poisson number of mean `n ∫_U f` of independent points of law
`f(x) dx / ∫_U f` on `U`. -/
def Thm11PoissonRealizationStep : Prop :=
  ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℕ → Ω → Set Plane),
      ∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)

/-! ## Preliminaries -/

/-- The rescaled height function `ū_n = n^{-1/2} u_n` is non-negative. -/
lemma rescaledHeight_nonneg (φ : PlanarNorm) (n : ℕ) (A : Set Plane) (x : Plane) : 0 ≤ rescaledHeight φ n A x :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg _)

/-- Locality of viscosity supersolutions (Definition 4.1(ii)) in an open set `U`: if `v` is a supersolution in `U`
and `w = v` in `U` is lower semicontinuous on `U`, then `w` is a supersolution in `U` (a touching ball at `x₀ ∈ U` may
be shrunk into `U`). -/
lemma IsViscositySupersolution.congr {H f : Plane → ℝ} {U : Set Plane} {v w : Plane → ℝ} (hU : IsOpen U)
    (hv : IsViscositySupersolution H f U v) (hvw : EqOn v w U) (hw : LowerSemicontinuousOn w U) :
    IsViscositySupersolution H f U w := by
  refine ⟨hw, fun x₀ hx₀ ψ hψ hψw => hv.2 x₀ hx₀ ψ hψ ?_⟩
  obtain ⟨r, hr, hle, heq⟩ := hψw
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  refine ⟨min r (ρ / 2), lt_min hr (half_pos hρ), fun y hy => ?_, ?_⟩
  · have hyU : y ∈ U :=
      hball (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)) hy)
    rw [hvw hyU]
    exact hle y (Metric.closedBall_subset_closedBall (min_le_left _ _) hy)
  · rw [heq, hvw hx₀]

/-! ## Uniqueness -/

/-- **Uniqueness for eq. `eq:eikonal`** ("Lemma 4.4 already implies that if eq. `eq:eikonal` has a
viscosity solution, then it is unique"): two viscosity solutions of the Dirichlet problem (Definition 4.2) agree on
`Ū`. -/
theorem eqOn_closure_of_isViscositySolutionDirichlet (h44 : Lemma44ComparisonStmt) {φ : PlanarNorm}
    {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    {u₁ u₂ : Plane → ℝ} (h₁ : IsViscositySolutionDirichlet φ.effHamiltonian f U u₁)
    (h₂ : IsViscositySolutionDirichlet φ.effHamiltonian f U u₂) : EqOn u₁ u₂ (closure U) := by
  have key : ∀ {a b : Plane → ℝ}, IsViscositySolutionDirichlet φ.effHamiltonian f U a →
      IsViscositySolutionDirichlet φ.effHamiltonian f U b → ∀ x ∈ U, a x ≤ b x := fun ha hb =>
    h44 φ U f hU hUb hf.2.1 hf.2.2 _ _ ha.1.upperSemicontinuousOn hb.1.lowerSemicontinuousOn ha.2.1.2.1
      hb.2.1.2.2 (fun x hx => ((ha.2.2 x hx).trans (hb.2.2 x hx).symm).le)
  intro x hx
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · exact le_antisymm (key h₁ h₂ x hx) (key h₂ h₁ x hx)
  · exact (h₁.2.2 x hx).trans (h₂.2.2 x hx).symm

/-! ## The pathwise argument -/

/-- **Pathwise core of the proof of Theorem 1.1**. Let `(u_n)` be a sequence of functions on
`ℝ²` with `u_n ≥ 0` (`n ≥ 1`) and `limsup_n sup_{ℝ²} u_n ≤ C` (the conclusion of Lemma 4.2), whose half-relaxed limits
satisfy `u^* = u_* = 0` on `∂U` (Lemma 4.3), `H̄_φ(Du^*) ≤ f` and `H̄_φ(Du_*) ≥ f` in `U` (Propositions 4.3, 4.4, as
`EReal`-valued functions). Then there is a viscosity solution `ū` of eq. `eq:eikonal` (Definition 4.2) with
`u_n → ū` uniformly in `Ū`.

Proof as in the paper: `u^*`, `u_*` are semicontinuous and `0 ≤ u_* ≤ u^* ≤ C`, hence real-valued; they
satisfy the hypotheses of Lemma 4.4, so `u^* ≤ u_*` in `U`, and `u^* = u_*` in `Ū`; the common
value `ū` is continuous on `Ū` and `u_n → ū` uniformly in `Ū`. -/
theorem exists_isViscositySolutionDirichlet_tendstoUniformlyOn (h44 : Lemma44ComparisonStmt) {φ : PlanarNorm}
    {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    {u : ℕ → Plane → ℝ} {C : ℝ} (hnonneg : ∀ n : ℕ, 1 ≤ n → ∀ y : Plane, 0 ≤ u n y)
    (hC : limsup (fun n : ℕ => ⨆ y : Plane, (u n y : EReal)) atTop ≤ (C : EReal))
    (hbdry : ∀ x₀ ∈ frontier U, upperHalfRelaxedLimit u x₀ = 0 ∧ lowerHalfRelaxedLimit u x₀ = 0)
    (hsub : IsViscositySubsolutionEReal φ.effHamiltonian f U (upperHalfRelaxedLimit u))
    (hsuper : IsViscositySupersolutionEReal φ.effHamiltonian f U (lowerHalfRelaxedLimit u)) :
    ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
      TendstoUniformlyOn u ū atTop (closure U) := by
  have hlow0 : ∀ x, (0 : EReal) ≤ lowerHalfRelaxedLimit u x :=
    le_lowerHalfRelaxedLimit_of_le fun n hn y => EReal.coe_nonneg.2 (hnonneg n hn y)
  have hupC : ∀ x, upperHalfRelaxedLimit u x ≤ C := upperHalfRelaxedLimit_le_of_limsup_le hC
  have hlu := lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u
  have h0 : (0 : EReal) ≠ ⊥ := EReal.zero_ne_bot
  -- the half-relaxed limits are real-valued
  obtain ⟨w, hw⟩ : ∃ w : Plane → ℝ, ∀ x, (w x : EReal) = upperHalfRelaxedLimit u x :=
    ⟨fun x => (upperHalfRelaxedLimit u x).toReal, fun x => EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hupC x)) (ne_bot_of_le_ne_bot h0 ((hlow0 x).trans (hlu x)))⟩
  obtain ⟨v, hv⟩ : ∃ v : Plane → ℝ, ∀ x, (v x : EReal) = lowerHalfRelaxedLimit u x :=
    ⟨fun x => (lowerHalfRelaxedLimit u x).toReal, fun x => EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top C) ((hlu x).trans (hupC x))) (ne_bot_of_le_ne_bot h0 (hlow0 x))⟩
  have hwfun : (fun x => (w x : EReal)) = upperHalfRelaxedLimit u := funext hw
  have hvfun : (fun x => (v x : EReal)) = lowerHalfRelaxedLimit u := funext hv
  -- the hypotheses of the comparison principle (Lemma 4.4)
  have hsubw : IsViscositySubsolution φ.effHamiltonian f U w :=
    isViscositySubsolutionEReal_coe_iff.1 (by rw [hwfun]; exact hsub)
  have hsuperv : IsViscositySupersolution φ.effHamiltonian f U v :=
    isViscositySupersolutionEReal_coe_iff.1 (by rw [hvfun]; exact hsuper)
  have hwusc : UpperSemicontinuousOn w (closure U) := upperSemicontinuousOn_coe_ereal_iff.1
    (by rw [hwfun]; exact (upperSemicontinuous_upperHalfRelaxedLimit u).upperSemicontinuousOn _)
  have hvlsc : LowerSemicontinuousOn v (closure U) := lowerSemicontinuousOn_coe_ereal_iff.1
    (by rw [hvfun]; exact (lowerSemicontinuous_lowerHalfRelaxedLimit u).lowerSemicontinuousOn _)
  have hbd : ∀ x ∈ frontier U, w x = 0 ∧ v x = 0 := fun x hx => by
    have h1 := hw x
    have h2 := hv x
    rw [(hbdry x hx).1] at h1
    rw [(hbdry x hx).2] at h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hwv : ∀ x ∈ U, w x ≤ v x := h44 φ U f hU hUb hf.2.1 hf.2.2 w v hwusc hvlsc hsubw hsuperv
    fun x hx => ((hbd x hx).1.trans (hbd x hx).2.symm).le
  have hvw : ∀ x, v x ≤ w x := fun x => EReal.coe_le_coe_iff.1 (by rw [hw, hv]; exact hlu x)
  -- `u^* = u_*` in `Ū`
  have heq : ∀ x ∈ closure U, v x = w x := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · exact le_antisymm (hvw x) (hwv x hx)
    · exact (hbd x hx).2.trans (hbd x hx).1.symm
  have hup : ∀ x ∈ closure U, upperHalfRelaxedLimit u x = w x := fun x _ => (hw x).symm
  have hlow : ∀ x ∈ closure U, lowerHalfRelaxedLimit u x = w x := fun x hx => by rw [← hv x, heq x hx]
  have hcont : ContinuousOn w (closure U) := continuousOn_of_halfRelaxedLimit_eq hup hlow
  refine ⟨w, ⟨hcont, ⟨hcont.mono subset_closure, hsubw, hsuperv.congr hU (fun x hx => heq x (subset_closure hx))
    (hcont.mono subset_closure).lowerSemicontinuousOn⟩, fun x hx => (hbd x hx).1⟩,
    tendstoUniformlyOn_of_halfRelaxedLimit_eq hUb.isCompact_closure hup hlow⟩

/-! ## The almost-sure statement and Theorem 1.1 -/

/-- **Almost-sure part of Theorem 1.1**, from Lemmas 4.2, 4.3 (corrected form), 4.4 and
Propositions 4.3, 4.4: under the hypotheses of Theorem 1.1, for every probability space `(Ω, P)` and every sequence
`X_n` of Poisson processes of intensity `n f` in `U`, on an event of probability 1 the rescaled height functions
`ū_n` converge uniformly in `Ū` to a viscosity solution of eq. `eq:eikonal`. -/
theorem ae_exists_isViscositySolutionDirichlet_tendstoUniformlyOn (h42 : Lemma42LInfEstimateStmt.{u})
    (h43 : Lemma43BoundaryContinuityCorrectedStmt.{u}) (hP43 : Prop43SubsolutionStmt.{u})
    (hP44 : Prop44SupersolutionStmt.{u}) (h44 : Lemma44ComparisonStmt) {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane)
    (hX : ∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
      TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U) := by
  obtain ⟨C, -, hC⟩ := h42 φ U f hφ hU hUb hf
  obtain ⟨A, -, hA⟩ := h43 φ U hUb hU hPE hcomp
  filter_upwards [hC Ω P X hX, hA f hf Ω P X hX, hP43 φ U f hU hUb hf Ω P X hX,
    hP44 φ U f hφ hU hUb hf Ω P X hX] with ω h1 h2 h3 h4
  exact exists_isViscositySolutionDirichlet_tendstoUniformlyOn h44 hU hUb hf
    (fun n _ y => rescaledHeight_nonneg φ n (X n ω) y) h1 h2.2 h3 h4

/-- **Theorem 1.1** (`theorem:pareto-convergence`), from its steps:
Lemma 4.2, Lemma 4.3 (corrected form), Propositions 4.3 and 4.4, Lemma 4.4, and the
existence of the random model (`Thm11PoissonRealizationStep`). The solution `ū` is the common value `u^* = u_*` for
one realization of the processes; it is unique on `Ū` by Lemma 4.4, so the limit of every realization, for every
coupling, is `ū`. -/
theorem thm11_of_steps (hPois : Thm11PoissonRealizationStep.{u}) (h42 : Lemma42LInfEstimateStmt.{u})
    (h43 : Lemma43BoundaryContinuityCorrectedStmt.{u}) (hP43 : Prop43SubsolutionStmt.{u})
    (hP44 : Prop44SupersolutionStmt.{u}) (h44 : Lemma44ComparisonStmt) : Thm11ParetoConvergenceStmt.{u} := by
  intro φ U f hφ hU hUb hPE hcomp hf
  obtain ⟨Ω₀, _, P₀, _, X₀, hX₀⟩ := hPois U f hU hUb hf
  haveI : (ae P₀).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P₀)
  obtain ⟨-, ū, hū, -⟩ := (ae_exists_isViscositySolutionDirichlet_tendstoUniformlyOn h42 h43 hP43 hP44 h44 hφ hU
    hUb hPE hcomp hf Ω₀ P₀ X₀ hX₀).exists
  refine ⟨ū, hū, fun u' hu' => eqOn_closure_of_isViscositySolutionDirichlet h44 hU hUb hf hu' hū, ?_⟩
  intro Ω _ P _ X hX
  filter_upwards [ae_exists_isViscositySolutionDirichlet_tendstoUniformlyOn h42 h43 hP43 hP44 h44 hφ hU hUb hPE
    hcomp hf Ω P X hX] with ω hω
  obtain ⟨ū', hū', hconv⟩ := hω
  exact hconv.congr_right (eqOn_closure_of_isViscositySolutionDirichlet h44 hU hUb hf hū' hū)

end ParetoPeeling
