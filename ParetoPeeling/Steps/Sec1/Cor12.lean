import ParetoPeeling.Statements.Section1
import ParetoPeeling.Proofs.Sec4.Counterexample
import ParetoPeeling.Proofs.Sec4.Geometry
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Steps.Sec4.Prop42
import ParetoPeeling.Steps.Sec4.Lemma42
import ParetoPeeling.Infra.HalfRelaxed

/-!
# Corollary 1.2: reduction to Propositions 4.3 and 4.4

Corollary 1.2 (`cor:compatible-counterexample`) is
proved here from Propositions 4.3 and 4.4 (`Prop43SubsolutionStmt`, `Prop44SupersolutionStmt`), with the data of
Proposition 4.6: `U = (-1, 1)²`, `φ(x) = max(√2 |x₁|, ‖x‖₂)`, `f ≡ 1`.

* `φ` has a boundary facet (the segment `{1/√2} × [-1/√2, 1/√2]`), `U` is open, bounded and convex, hence Pareto
  efficient (Lemma 4.1, `lemma41`), and not compatible with `φ` (Proposition 4.6, `prop46`).
* Almost surely every `X_n` is a finite subset of `U` (`IsPoissonPointProcess.ae_finite_inter`,
  `IsPoissonPointProcess.ae_inter_eq_empty_of_measure_eq_zero`), so `ū_n = 0` on `∂U` (Proposition 4.2, `prop42`).
* If `ū_n → ū` uniformly in `Ū` with `ū ∈ C(Ū)`, then `u^* = u_* = ū` in `U`
  (`upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn`), so Propositions 4.3 and 4.4 make `ū` a viscosity solution of
  `H̄_φ(Dū) = 1` in `U`, and `ū = 0` on `∂U`: a viscosity solution of eq. `eq:eikonal`, which Proposition 4.6
  excludes.
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

universe u

lemma convex_openSquare : Convex ℝ openSquare := by
  intro x hx y hy a b ha hb hab
  simp only [openSquare, mem_setOf_eq] at hx hy ⊢
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  refine ⟨?_, ?_⟩
  · have := convex_Ioo (-1 : ℝ) 1 hx0 hy0 ha hb hab
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  · have := convex_Ioo (-1 : ℝ) 1 hx1 hy1 ha hb hab
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this

/-- The norm `φ(x) = max(√2 |x₁|, ‖x‖₂)` of Proposition 4.6 satisfies eq. `eq:linear-assumption`: the segment
`{1/√2} × [-1/√2, 1/√2]` lies on `{φ = 1}`. -/
lemma hasBoundaryFacet_counterexampleNorm : counterexampleNorm.HasBoundaryFacet := by
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set s : ℝ := Real.sqrt 2 / 2 with hsdef
  have hs : 0 < s := by positivity
  have hss : Real.sqrt 2 * s = 1 := by rw [hsdef, mul_div_assoc', hr2]; norm_num
  have hs2 : 2 * s ^ 2 = 1 := by rw [hsdef, div_pow, sq, hr2]; norm_num
  refine ⟨pt s (-s), pt s s, fun h => ?_, ?_⟩
  · have := congrArg (fun x : Plane => x 1) h
    simp only [pt_one] at this
    linarith
  · rintro x ⟨θ₁, θ₂, h₁, h₂, h₁₂, rfl⟩
    show counterexampleNorm (θ₁ • pt s (-s) + θ₂ • pt s s) = 1
    rw [counterexampleNorm_apply]
    have hx0 : (θ₁ • pt s (-s) + θ₂ • pt s s) 0 = s := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
      rw [← add_mul, h₁₂, one_mul]
    have hn : ‖θ₁ • pt s (-s) + θ₂ • pt s s‖ ≤ 1 := by
      have h := norm_sq_eq_coord (θ₁ • pt s (-s) + θ₂ • pt s s)
      rw [hx0] at h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one] at h
      have hθ : (θ₁ * -s + θ₂ * s) ^ 2 ≤ s ^ 2 := by
        have : θ₁ * -s + θ₂ * s = s * (θ₂ - θ₁) := by ring
        rw [this, mul_pow]
        have : (θ₂ - θ₁) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg s]
      have h1 : ‖θ₁ • pt s (-s) + θ₂ • pt s s‖ ^ 2 ≤ 1 := by rw [h]; nlinarith
      nlinarith [norm_nonneg (θ₁ • pt s (-s) + θ₂ • pt s s)]
    rw [hx0, abs_of_pos hs, hss]
    exact max_eq_left hn

lemma isAdmissibleDensity_one : IsAdmissibleDensity openSquare fun _ => 1 :=
  ⟨⟨1, fun _ _ => le_rfl⟩, fun _ _ => one_pos, continuousOn_const⟩

/-- A real-valued `ū` that agrees in the open set `U` with an extended-real viscosity subsolution `w` and is upper
semicontinuous in `U` is a viscosity subsolution (a touching ball may be shrunk into `U`). -/
lemma IsViscositySubsolutionEReal.of_eqOn {H f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    {w : Plane → EReal} {ū : Plane → ℝ} (hw : IsViscositySubsolutionEReal H f U w)
    (heq : ∀ y ∈ U, w y = (ū y : EReal)) (husc : UpperSemicontinuousOn ū U) :
    IsViscositySubsolution H f U ū := by
  refine ⟨husc, fun x₀ hx₀ ψ hψ ⟨r, hr, hle, hψx⟩ => hw.2 x₀ hx₀ ψ hψ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  refine ⟨min r (ε / 2), lt_min hr (half_pos hε), fun y hy => ?_, by rw [heq x₀ hx₀, hψx]⟩
  have hyU : y ∈ U := hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
    ((min_le_right _ _).trans_lt (half_lt_self hε)))
  rw [heq y hyU]
  exact EReal.coe_le_coe_iff.mpr (hle y (Metric.closedBall_subset_closedBall (min_le_left _ _) hy))

/-- The supersolution analogue of `IsViscositySubsolutionEReal.of_eqOn`. -/
lemma IsViscositySupersolutionEReal.of_eqOn {H f : Plane → ℝ} {U : Set Plane} (hU : IsOpen U)
    {v : Plane → EReal} {ū : Plane → ℝ} (hv : IsViscositySupersolutionEReal H f U v)
    (heq : ∀ y ∈ U, v y = (ū y : EReal)) (hlsc : LowerSemicontinuousOn ū U) :
    IsViscositySupersolution H f U ū := by
  refine ⟨hlsc, fun x₀ hx₀ ψ hψ ⟨r, hr, hle, hψx⟩ => hv.2 x₀ hx₀ ψ hψ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  refine ⟨min r (ε / 2), lt_min hr (half_pos hε), fun y hy => ?_, by rw [heq x₀ hx₀, hψx]⟩
  have hyU : y ∈ U := hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
    ((min_le_right _ _).trans_lt (half_lt_self hε)))
  rw [heq y hyU]
  exact EReal.coe_le_coe_iff.mpr (hle y (Metric.closedBall_subset_closedBall (min_le_left _ _) hy))

/-- Almost surely every `X_n` of a sequence of Poisson processes of intensity `n f` in a bounded `U`
(`f` admissible) is a finite subset of `U`. -/
lemma ae_forall_finite_subset {U : Set Plane} {f : Plane → ℝ} (hUm : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Set Plane}
    (hX : ∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, (X n ω).Finite ∧ X n ω ⊆ U := by
  rw [ae_all_iff]
  intro n
  have hfin := (hX n).ae_finite_inter hUm (hf.poissonIntensity_lt_top hUb n U)
  have hout := (hX n).ae_inter_eq_empty_of_measure_eq_zero hUm.compl (by
    rw [poissonIntensity_apply _ _ hUm.compl, Set.compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure])
  filter_upwards [hfin, hout] with ω h1 h2
  have hsub : X n ω ⊆ U := fun x hx => by
    by_contra hxU
    have : x ∈ X n ω ∩ Uᶜ := ⟨hx, hxU⟩
    rw [h2] at this
    exact this
  refine ⟨?_, hsub⟩
  rwa [Set.inter_eq_left.mpr hsub] at h1

/-- **Corollary 1.2** (`cor:compatible-counterexample`)
from Propositions 4.3 and 4.4 (Proposition 4.6, Lemma 4.1 and Proposition 4.2 are proved). -/
theorem cor12_of_prop43_prop44 (h43 : Prop43SubsolutionStmt.{u}) (h44 : Prop44SupersolutionStmt.{u}) :
    Cor12CompatibleCounterexampleStmt.{u} := by
  have hU := isOpen_openSquare
  have hUb := isBounded_openSquare
  have hPE : IsParetoEfficient counterexampleNorm openSquare :=
    lemma41 thm21 _ _ hU hUb convex_openSquare
  refine ⟨counterexampleNorm, openSquare, fun _ => 1, hasBoundaryFacet_counterexampleNorm, hU, hUb, hPE,
    prop46.1, isAdmissibleDensity_one, ?_⟩
  intro Ω _ P _ X hX
  filter_upwards [h43 counterexampleNorm openSquare _ hU hUb isAdmissibleDensity_one Ω P X hX,
    h44 counterexampleNorm openSquare _ hasBoundaryFacet_counterexampleNorm hU hUb isAdmissibleDensity_one
      Ω P X hX, ae_forall_finite_subset hU.measurableSet hUb isAdmissibleDensity_one hX]
    with ω hsub hsup hfin
  rintro ⟨ū, hūc, hūu⟩
  -- `u^* = u_* = ū` in `U`
  have hnhds : ∀ y ∈ openSquare, closure openSquare ∈ 𝓝 y := fun y hy =>
    Filter.mem_of_superset (hU.mem_nhds hy) subset_closure
  have hup : ∀ y ∈ openSquare,
      upperHalfRelaxedLimit (fun n => rescaledHeight counterexampleNorm n (X n ω)) y = (ū y : EReal) :=
    fun y hy => upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn (hnhds y hy) hūu
      (hūc.continuousAt (hnhds y hy))
  have hlow : ∀ y ∈ openSquare,
      lowerHalfRelaxedLimit (fun n => rescaledHeight counterexampleNorm n (X n ω)) y = (ū y : EReal) :=
    fun y hy => lowerHalfRelaxedLimit_eq_of_tendstoUniformlyOn (hnhds y hy) hūu
      (hūc.continuousAt (hnhds y hy))
  have hūU : ContinuousOn ū openSquare := hūc.mono subset_closure
  -- `ū = 0` on `∂U`: `ū_n = 0` there (Proposition 4.2)
  have hbd : ∀ x ∈ frontier openSquare, ū x = 0 := by
    intro x hx
    have hxU : x ∉ openSquare := by rw [hU.frontier_eq] at hx; exact hx.2
    have hzero : ∀ n : ℕ, rescaledHeight counterexampleNorm n (X n ω) x = 0 := by
      intro n
      have h0 := prop42 counterexampleNorm openSquare hUb hU hPE (X n ω) (hfin n).1
        ((hfin n).2.trans subset_closure) x hxU
      simp [rescaledHeight, heightReal, h0]
    have hlim := hūu.tendsto_at (frontier_subset_closure hx)
    simp only [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact prop46.2 ⟨ū, hūc, ⟨hūU, hsub.of_eqOn hU hup hūU.upperSemicontinuousOn,
    hsup.of_eqOn hU hlow hūU.lowerSemicontinuousOn⟩, hbd⟩

end ParetoPeeling
