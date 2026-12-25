import ParetoPeeling.Statements.Thm11Sharpness
import ParetoPeeling.Steps.Sec4.Prop43Refutation
import ParetoPeeling.Proofs.Sec1.Realization

/-! # Strict upper tests obstruct the printed convergence conclusion -/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling

universe u

/-- A pathwise strict upper test contradicts uniform convergence to a viscosity
solution. The probability space is obtained from the Poisson realization theorem. -/
theorem sharpness_not_convergence_of_strict_test
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (hbad : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∃ x ∈ U, ∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x ∧
        TouchesFromAboveEReal ψ (upperHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω))) x ∧
        f x < φ.effHamiltonian (gradient ψ x)) :
    ¬ SharpnessConvergenceConclusion.{u} φ U f := by
  rintro ⟨ū, hsol, -, hconv⟩
  obtain ⟨Ω, _, P, _, X, hX⟩ := thm11PoissonRealizationStep.{u} U f hU hb hf
  haveI : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hωconv, x, hx, ψ, hsmooth, htouch, hviol⟩ :=
    ((hconv Ω P X hX).and (hbad Ω P X hX)).exists
  have heq : ∀ y ∈ U, upperHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) y =
      (ū y : EReal) := by
    intro y hy
    have hnhds : closure U ∈ 𝓝 y := mem_of_superset (hU.mem_nhds hy) subset_closure
    exact upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn hnhds hωconv (hsol.1.continuousAt hnhds)
  obtain ⟨r, hr, hbound, hvalue⟩ := htouch
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 hU x hx
  have htest : TouchesFromAboveEReal ψ (fun y => (ū y : EReal)) x := by
    refine ⟨min r (s / 2), lt_min hr (half_pos hs), ?_, ?_⟩
    · intro y hy
      have hyr : y ∈ Metric.closedBall x r :=
        Metric.closedBall_subset_closedBall (min_le_left _ _) hy
      have hyU : y ∈ U := hsU (by
        rw [Metric.mem_ball]
        have hy' := Metric.mem_closedBall.1 hy
        exact lt_of_le_of_lt hy' (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs)))
      change (ū y : EReal) ≤ (ψ y : EReal)
      rw [← heq y hyU]
      exact hbound y hyr
    · change (ψ x : EReal) = (ū x : EReal)
      rw [← heq x hx]
      exact hvalue
  have hsub : IsViscositySubsolutionEReal φ.effHamiltonian f U (fun y => (ū y : EReal)) :=
    isViscositySubsolutionEReal_coe_iff.2 hsol.2.1.2.1
  exact (not_lt_of_ge (hsub.2 x hx ψ hsmooth htest)) hviol

end ParetoPeeling
