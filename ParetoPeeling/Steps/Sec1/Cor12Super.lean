import ParetoPeeling.Steps.Sec1.Cor12

/-!
# Corollary 1.2 from Proposition 4.4 alone

Corollary 1.2 (`cor:compatible-counterexample`) is
reduced here to Proposition 4.4 (`Prop44SupersolutionStmt`) alone. The printed proof and the reduction
`cor12_of_prop43_prop44` also use Proposition 4.3 (`Prop43SubsolutionStmt`), which is false in
general; this route avoids it.

Data of Proposition 4.6: `U = (-1, 1)²`, `φ(x) = max(√2 |x₁|, ‖x‖₂)`, `f ≡ 1`.

* The proof of Proposition 4.6 compares the explicit viscosity subsolution
  `w_N(x) = ½ min(N(1 - |x₁|), 1 - |x₂|)` of `H̄_φ(Dw) ≤ 1` with a solution of eq. `eq:eikonal` through the
  comparison principle, Lemma 4.4 (`lemma44_comparison`). Lemma 4.4 needs of the other function only that it be a
  real-valued viscosity supersolution of `H̄_φ(Dv) ≥ 1` in `U`, lower semicontinuous in `Ū`, with `v ≥ w_N` on `∂U`.
  Hence no `v ∈ C(Ū)` with `v = 0` on `∂U` is a viscosity supersolution
  (`counterexample_not_supersolution_zero_boundary`): `v(-1 + 1/N, 0) ≥ w_N(-1 + 1/N, 0) ≥ ½` for all `N`, against
  `v(-1, 0) = 0` and continuity.
* If `ū_n → ū` uniformly in `Ū` with `ū ∈ C(Ū)`, then `u_* = ū` in `U`
  (`lowerHalfRelaxedLimit_eq_of_tendstoUniformlyOn`), so Proposition 4.4 makes `ū` a viscosity supersolution of
  `H̄_φ(Dū) ≥ 1` in `U`; `ū = 0` on `∂U` by Proposition 4.2 (`prop42`), almost surely. The subsolution half of
  eq. `eq:eikonal`, i.e. Proposition 4.3, is never used.
-/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling

universe u

/-- No `v ∈ C(Ū)` with `v = 0` on `∂U` is a viscosity supersolution of `H̄_φ(Dv) ≥ 1` in `U = (-1, 1)²`, for
`φ(x) = max(√2 |x₁|, ‖x‖₂)` (the supersolution half of the proof of Proposition 4.6),
from the steps of Proposition 4.6 and Lemma 4.4: `w_N ≤ v` in `U`
by Lemma 4.4, and `w_N(-1 + 1/N, 0) ≥ ½`. This is the part of Proposition 4.6 that Corollary 1.2 needs once
Proposition 4.3 (false in general) is avoided. -/
theorem counterexample_not_supersolution_zero_boundary_of_steps (hflat : Prop46FlatBasisStep)
    (hgrad : Prop46TestGradientStep) (h44 : Lemma44ComparisonStmt) :
    ¬ ∃ v : Plane → ℝ, ContinuousOn v (closure openSquare) ∧
      IsViscositySupersolution counterexampleNorm.effHamiltonian (fun _ => 1) openSquare v ∧
      ∀ x ∈ frontier openSquare, v x = 0 := by
  rintro ⟨v, hvcont, hvsup, hv0⟩
  have hge : ∀ n : ℕ, 1 / 2 ≤ v (pt (-1 + 1 / ((n : ℝ) + 1)) 0) := by
    intro n
    have hN : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hcmp := h44 counterexampleNorm openSquare (fun _ => 1) isOpen_openSquare isBounded_openSquare
      (fun _ _ => one_pos) continuousOn_const (counterexampleSubsolution ((n : ℝ) + 1)) v
      (continuous_counterexampleSubsolution _).continuousOn.upperSemicontinuousOn
      hvcont.lowerSemicontinuousOn
      (counterexampleSubsolution_isViscositySubsolution hflat hgrad _) hvsup
      (fun x hx => by
        rw [hv0 x hx]
        refine counterexampleSubsolution_nonpos_of_not_mem hN fun hxU => ?_
        rw [isOpen_openSquare.frontier_eq] at hx
        exact hx.2 hxU)
      _ (counterexamplePoint_mem n)
    exact (counterexampleSubsolution_point n).trans hcmp
  have hlim : Tendsto (fun n : ℕ => v (pt (-1 + 1 / ((n : ℝ) + 1)) 0)) atTop (𝓝 0) := by
    have hc := (hvcont (pt (-1) 0) (frontier_subset_closure mem_frontier_openSquare)).tendsto
    rw [hv0 _ mem_frontier_openSquare] at hc
    exact hc.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_counterexamplePoint,
      Eventually.of_forall fun n => subset_closure (counterexamplePoint_mem n)⟩)
  have := ge_of_tendsto hlim (Eventually.of_forall hge)
  norm_num at this

/-- No `v ∈ C(Ū)` with `v = 0` on `∂U` is a viscosity supersolution of `H̄_φ(Dv) ≥ 1` in `U = (-1, 1)²`
(Proposition 4.6 data). Unconditional. -/
theorem counterexample_not_supersolution_zero_boundary :
    ¬ ∃ v : Plane → ℝ, ContinuousOn v (closure openSquare) ∧
      IsViscositySupersolution counterexampleNorm.effHamiltonian (fun _ => 1) openSquare v ∧
      ∀ x ∈ frontier openSquare, v x = 0 :=
  counterexample_not_supersolution_zero_boundary_of_steps prop46FlatBasisStep_holds
    prop46TestGradientStep_holds lemma44_comparison

/-- **Corollary 1.2** (`cor:compatible-counterexample`)
from Proposition 4.4 alone. The printed proof also uses Proposition 4.3, false in
general; here only the supersolution property of the limit is used
(`counterexample_not_supersolution_zero_boundary`, from the proof of Proposition 4.6). -/
theorem cor12_of_prop44 (h44 : Prop44SupersolutionStmt.{u}) :
    Cor12CompatibleCounterexampleStmt.{u} := by
  have hU := isOpen_openSquare
  have hUb := isBounded_openSquare
  have hPE : IsParetoEfficient counterexampleNorm openSquare :=
    lemma41 thm21 _ _ hU hUb convex_openSquare
  refine ⟨counterexampleNorm, openSquare, fun _ => 1, hasBoundaryFacet_counterexampleNorm, hU, hUb, hPE,
    prop46.1, isAdmissibleDensity_one, ?_⟩
  intro Ω _ P _ X hX
  filter_upwards [h44 counterexampleNorm openSquare _ hasBoundaryFacet_counterexampleNorm hU hUb
      isAdmissibleDensity_one Ω P X hX, ae_forall_finite_subset hU.measurableSet hUb isAdmissibleDensity_one hX]
    with ω hsup hfin
  rintro ⟨ū, hūc, hūu⟩
  -- `u_* = ū` in `U`
  have hnhds : ∀ y ∈ openSquare, closure openSquare ∈ 𝓝 y := fun y hy =>
    Filter.mem_of_superset (hU.mem_nhds hy) subset_closure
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
  exact counterexample_not_supersolution_zero_boundary
    ⟨ū, hūc, hsup.of_eqOn hU hlow hūU.lowerSemicontinuousOn, hbd⟩

end ParetoPeeling
