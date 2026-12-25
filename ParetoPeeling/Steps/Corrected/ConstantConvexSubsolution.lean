import ParetoPeeling.Steps.Corrected.ConstantConvexTangent
import ParetoPeeling.Steps.Corrected.ConstantConvexPositive

/-! # Viscosity subsolution property of the support envelope -/

open Set Metric Filter
open scoped InnerProductSpace Topology

namespace ParetoPeeling

/-- The support envelope is a viscosity subsolution in the domain. -/
theorem constantConvexEnvelope_subsolution (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet)
    {U : Set Plane} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUconv : Convex ℝ U) {c : ℝ} (hc : 0 < c) :
    IsViscositySubsolution φ.effHamiltonian (fun _ => c) U
      (constantConvexEnvelope φ U c) := by
  refine ⟨(constantConvexEnvelope_continuousOn φ hφ hUo hUb hUconv c).upperSemicontinuousOn, ?_⟩
  intro x hx ψ hψ htouch
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hx)
  have hball : closedBall x (δ / 2) ⊆ closure U :=
    (closedBall_subset_ball (by linarith)).trans (hδU.trans subset_closure)
  have hpos := constantConvexEnvelope_pos_of_closedBall_subset φ hφ hUb
    (by linarith : 0 < δ / 2) hc hball
  let p := -gradient ψ x
  have hgap : constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ ≤
      constantConvexEnvelope φ U c x := by
    have hs : constantConvexSupport (closure U) p ≤
        constantConvexEnvelope φ U c x + ⟪p, x⟫_ℝ := by
      apply csSup_le ((show (closure U).Nonempty from ⟨x, subset_closure hx⟩).image _)
      rintro _ ⟨y, hy, rfl⟩
      have ht := constantConvexEnvelope_le_upper_test_tangent φ hφ hUb hUconv
        (subset_closure hx) hψ htouch hy
      have hy0 := constantConvexEnvelope_nonneg φ hUb c hy
      dsimp [p]
      rw [inner_neg_left, inner_neg_left, inner_sub_right] at *
      linarith
    linarith
  have hH := φ.zero_le_effHamiltonian p
  by_cases hp : 0 < φ.effHamiltonian p
  · have hupper := constantConvexEnvelope_le φ hUb c (subset_closure hx) hp
    have hs : 0 < Real.sqrt (φ.effHamiltonian p) := Real.sqrt_pos.2 hp
    have hmul : constantConvexEnvelope φ U c x * Real.sqrt (φ.effHamiltonian p) ≤
        Real.sqrt c * (constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ) := by
      apply (le_div_iff₀ hs).1
      simpa [mul_div_assoc] using hupper
    have hbound : Real.sqrt (φ.effHamiltonian p) ≤ Real.sqrt c := by
      have h := mul_le_mul_of_nonneg_left hgap (Real.sqrt_nonneg c)
      nlinarith
    have hsq := Real.sq_sqrt hH
    have hsqc := Real.sq_sqrt hc.le
    dsimp [p] at hbound hsq
    rw [φ.effHamiltonian_neg] at hbound hsq
    nlinarith [Real.sqrt_nonneg (φ.effHamiltonian (gradient ψ x)), Real.sqrt_nonneg c]
  · have hz : φ.effHamiltonian p = 0 := le_antisymm (le_of_not_gt hp) hH
    dsimp [p] at hz
    rw [φ.effHamiltonian_neg] at hz
    linarith

end ParetoPeeling
