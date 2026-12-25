import ParetoPeeling.Statements.Thm81Replacement
import ParetoPeeling.Steps.Thm81.LowerHalfRelaxed
import ParetoPeeling.Steps.Thm81.ActiveConeContact
import ParetoPeeling.Proofs.Thm81.LowerViscosityZeroTaylor

/-! # Pointwise combination of the cases of the lower viscosity inequality (the lower viscosity lemma)

`Thm81LowerViscosityAE` (input (A) of the comparison pair) follows from two named inputs:
* the two-active-cone case `Thm81LowerTwoConeAE`;
* the one-active-cone case `Thm81LowerOneConeAE`.
The zero-gradient case is `thm81LowerZeroGradientAE_holds` (proved). The no-active-cone case is
excluded by the finite-witness property of the lower limit, which holds almost surely with the
other real-valued properties of `poisson_exists_ae_real_peeling_limits_with_boundary`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

universe v

/-- Pointwise assembly: at a fixed sample `u`, the cases of the viscosity inequality for the lower
half-relaxed limit give the supersolution property. -/
theorem isViscositySupersolution_of_pointwise {d : ℕ} (hd : 2 ≤ d)
    {g : (Fin d × Bool) → Space d → ℝ} {U : Set (Space d)} {u : ℕ → Space d → ℝ}
    (hlsc : LowerSemicontinuous (fun x => (lowerHalfRelaxedLimit u x).toReal))
    (hfw : HasFiniteWitnessProperty (fun x => (lowerHalfRelaxedLimit u x).toReal))
    (hposE : ∀ x ∈ U, 0 < lowerHalfRelaxedLimit u x)
    (hZ : ∀ x0 ∈ U, ∀ ψ : Space d → ℝ, 0 < lowerHalfRelaxedLimit u x0 →
      DifferentiableAt ℝ ψ x0 →
      (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r, ψ y ≤ (lowerHalfRelaxedLimit u y).toReal) →
      ψ x0 = (lowerHalfRelaxedLimit u x0).toReal → gradient ψ x0 ≠ 0)
    (hT : ∀ x0 ∈ U, ∀ ψ : Space d → ℝ, 0 < lowerHalfRelaxedLimit u x0 →
      IsSmoothTestFunctionAt ψ x0 →
      (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r, ψ y ≤ (lowerHalfRelaxedLimit u y).toReal) →
      ψ x0 = (lowerHalfRelaxedLimit u x0).toReal → ∀ ks ks' : Fin d × Bool, ks ≠ ks' →
        (∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0) →
        (∀ q ∈ linfCone ks'.1 ks'.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0) → gradient ψ x0 = 0)
    (hO : ∀ x0 ∈ U, ∀ ψ : Space d → ℝ, IsSmoothTestFunctionAt ψ x0 →
      0 < lowerHalfRelaxedLimit u x0 →
      (∃ r > 0, ∀ y ∈ Metric.closedBall x0 r, ψ y ≤ (lowerHalfRelaxedLimit u y).toReal) →
      ψ x0 = (lowerHalfRelaxedLimit u x0).toReal →
      (∃ ks : Fin d × Bool, (∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0) ∧
        ∀ ks' : Fin d × Bool, ks' ≠ ks →
          ¬ ∀ q ∈ linfCone ks'.1 ks'.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0) →
      1 ≤ chainHamiltonian g (gradient ψ x0)) :
    IsViscositySupersolution (chainHamiltonian g) 1 U
      (fun x => (lowerHalfRelaxedLimit u x).toReal) := by
  unfold IsViscositySupersolution
  refine ⟨hlsc.lowerSemicontinuousOn U, ?_⟩
  intro x hx ψ hψ htouch
  obtain ⟨r, hr, hball, heq⟩ := htouch
  have hdiff : DifferentiableAt ℝ ψ x := thm81IsSmoothTestFunctionAt_differentiableAt hψ
  have hcpos := hposE x hx
  have hnz := hZ x hx ψ hcpos hdiff ⟨r, hr, hball⟩ heq
  obtain ⟨ks, hks⟩ :=
    exists_active_cone_of_finiteWitness_smooth_lower_test ⟨0, by omega⟩ hfw hψ hr hball heq
  by_cases hother : ∃ ks' : Fin d × Bool, ks' ≠ ks ∧
      ∀ q ∈ linfCone ks'.1 ks'.2, ⟪gradient ψ x, q⟫_ℝ ≤ 0
  · obtain ⟨ks', hne, hks'⟩ := hother
    exact absurd (hT x hx ψ hcpos hψ ⟨r, hr, hball⟩ heq ks ks' hne.symm hks hks') hnz
  · have hunique : ∀ ks' : Fin d × Bool, ks' ≠ ks →
        ¬ ∀ q ∈ linfCone ks'.1 ks'.2, ⟪gradient ψ x, q⟫_ℝ ≤ 0 :=
      fun ks' hne hks' => hother ⟨ks', hne, hks'⟩
    exact hO x hx ψ hψ hcpos ⟨r, hr, hball⟩ heq ⟨ks, hks, hunique⟩

