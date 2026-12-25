import ParetoPeeling.Steps.Corrected.ConstantConvexMinimizer
import ParetoPeeling.Steps.Corrected.ConstantConvexConcavity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Viscosity supersolution property of the support envelope -/

open Set Metric Filter
open scoped InnerProductSpace Topology

namespace ParetoPeeling

/-- The gradient of an affine support bound. -/
theorem hasGradientAt_support_affine (a b : ℝ) (p x : Plane) :
    HasGradientAt (fun y : Plane => a * (b - ⟪p, y⟫_ℝ)) (-a • p) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_const b x).sub ((hasFDerivAt_const p x).inner ℝ
    (hasFDerivAt_id x))).const_mul a).congr_fderiv ?_
  ext y
  simp

/-- The constant-convex support envelope is a viscosity supersolution in the
domain; a lower test has the gradient of an active affine support bound. -/
theorem constantConvexEnvelope_supersolution (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet)
    {U : Set Plane} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUconv : Convex ℝ U) {c : ℝ} (hc : 0 < c) :
    IsViscositySupersolution φ.effHamiltonian (fun _ => c) U
      (constantConvexEnvelope φ U c) := by
  refine ⟨(constantConvexEnvelope_continuousOn φ hφ hUo hUb hUconv c).lowerSemicontinuousOn, ?_⟩
  intro x hx ψ hψ htouch
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hx)
  have hball : closedBall x (δ / 2) ⊆ closure U :=
    (closedBall_subset_ball (by linarith)).trans (hδU.trans subset_closure)
  obtain ⟨p, hp, hvalue, -⟩ := exists_constantConvexEnvelope_minimizer φ hφ hUb
    (by linarith : 0 < δ / 2) hball c
  let g : Plane → ℝ := fun y => Real.sqrt c * (constantConvexSupport (closure U) p - ⟪p, y⟫_ℝ)
  have hmajor : ∀ᶠ y in 𝓝 x, constantConvexEnvelope φ U c y ≤ g y := by
    filter_upwards [closedBall_mem_nhds x (by linarith : 0 < δ / 2)] with y hy
    have hp' : 0 < φ.effHamiltonian p := Real.sqrt_pos.mp (by rw [hp]; norm_num)
    have h := constantConvexEnvelope_le φ hUb c (hball hy) hp'
    simpa [g, hp] using h
  obtain ⟨r, hr, hle, heq⟩ := htouch
  have hmin : IsLocalMin (fun y => g y - ψ y) x := by
    filter_upwards [hmajor, closedBall_mem_nhds x hr] with y hy hyball
    change g x - ψ x ≤ g y - ψ y
    rw [heq, hvalue, sub_self]
    exact sub_nonneg.mpr ((hle y hyball).trans hy)
  have hg := hasGradientAt_support_affine (Real.sqrt c) (constantConvexSupport (closure U) p) p x
  have hzero := hmin.fderiv_eq_zero
  change fderiv ℝ (g - ψ) x = 0 at hzero
  rw [fderiv_sub hg.differentiableAt hψ.differentiableAt] at hzero
  have hgrad : gradient ψ x = -(Real.sqrt c) • p := by
    have heq' : fderiv ℝ g x = fderiv ℝ ψ x := sub_eq_zero.mp hzero
    have : gradient ψ x = gradient g x := by simp only [gradient, heq']
    exact this.trans hg.gradient
  have hHp : φ.effHamiltonian p = 1 := by
    have hs := Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp (by rw [hp]; norm_num)))
    rw [hp] at hs
    norm_num at hs
    exact hs.symm
  rw [hgrad, neg_smul, φ.effHamiltonian_neg,
    φ.effHamiltonian_smul (Real.sqrt_pos.2 hc), hHp, mul_one, Real.sq_sqrt hc.le]

end ParetoPeeling
