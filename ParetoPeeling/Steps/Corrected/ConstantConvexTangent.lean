import ParetoPeeling.Steps.Corrected.ConstantConvexSupersolution
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Supporting planes of the concave support envelope -/

open Set Metric Filter
open scoped InnerProductSpace Topology

namespace ParetoPeeling

/-- A smooth upper test of the concave envelope defines a global upper
supporting plane on the closure. -/
theorem constantConvexEnvelope_le_upper_test_tangent (φ : PlanarNorm)
    (hφ : φ.HasBoundaryFacet) {U : Set Plane} (hUb : Bornology.IsBounded U)
    (hUconv : Convex ℝ U) {c : ℝ} {x : Plane} (hx : x ∈ closure U)
    {ψ : Plane → ℝ} (hψ : IsSmoothTestFunctionAt ψ x)
    (htouch : TouchesFromAbove ψ (constantConvexEnvelope φ U c) x)
    {y : Plane} (hy : y ∈ closure U) :
    constantConvexEnvelope φ U c y ≤ constantConvexEnvelope φ U c x +
      ⟪gradient ψ x, y - x⟫_ℝ := by
  let v := constantConvexEnvelope φ U c
  let d := y - x
  let g : ℝ → ℝ := fun t => ψ (x + t • d) - (v x + t * (v y - v x))
  obtain ⟨r, hr, hle, heq⟩ := htouch
  have hpath : Continuous (fun t : ℝ => x + t • d) := by fun_prop
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ closedBall x r := by
    have hp : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
      simpa using hpath.continuousAt.tendsto (x := 0)
    exact hp (closedBall_mem_nhds x hr)
  have hlocal : IsLocalMinOn g (Icc 0 1) 0 := by
    filter_upwards [self_mem_nhdsWithin, hevent.filter_mono nhdsWithin_le_nhds] with t ht hball
    have hconc := (constantConvexEnvelope_concaveOn φ hφ hUb hUconv c).2
      hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hcomb : (1 - t) • x + t • y = x + t • d := by
      dsimp [d]
      module
    rw [hcomb] at hconc
    have hupper := hle (x + t • d) hball
    dsimp [g, v] at *
    simp only [zero_smul, add_zero, zero_mul, add_zero]
    rw [heq]
    nlinarith
  have hg : HasDerivAt g ((fderiv ℝ ψ x) d - (v y - v x)) 0 := by
    have hp : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa only [zero_add, one_smul] using!
        ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const d))
    have hcomp := hψ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
    have ha := (hasDerivAt_const (0 : ℝ) (v x)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (v y - v x))
    simpa only [g, Function.comp_def, zero_add, one_mul] using! hcomp.sub ha
  have htan : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
    simpa using (sub_mem_posTangentConeAt_of_segment_subset
      (show segment ℝ (0 : ℝ) 1 ⊆ Icc 0 1 by rw [segment_eq_Icc zero_le_one]))
  have hder := hlocal.hasFDerivWithinAt_nonneg hg.hasFDerivAt.hasFDerivWithinAt htan
  have hgrad : (fderiv ℝ ψ x) d = ⟪gradient ψ x, d⟫_ℝ := by
    simp
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hder
  rw [hgrad] at hder
  dsimp [v, d] at *
  linarith

end ParetoPeeling
