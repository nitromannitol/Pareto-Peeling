import ParetoPeeling.Steps.Corrected.SharpnessCoordinates
import ParetoPeeling.Proofs.Sec7.DualOne
import ParetoPeeling.Steps.Sec6.Lemma63

/-! # Normalized cones in the sharpness construction -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- Positive rescalings of the two flat-cone generators preserve the
normal form of the flat and facet cones. -/
theorem sharpness_normalForm_of_scaled_axes (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) {p : Plane} (hp : p ∈ φ.cornerSet)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hM0 : M (pt 1 0) = a • φ.flatW p)
    (hM1 : M (pt 0 1) = b • φ.flatV p) :
    ∃ p' : Plane, p' ∈ (φ.compLinearEquiv M).cornerSet ∧
      (φ.compLinearEquiv M).flatCone p' = upperRightQuadrant ∧
      (φ.compLinearEquiv M).facetCone p' = {z | z 0 ≤ 0 ∧ 0 ≤ z 1} := by
  have he : cross (a • φ.flatW p) (b • φ.flatV p) ≠ 0 := by
    rw [cross_smul_left, cross_smul_right]
    exact ne_of_gt (mul_pos ha (mul_pos hb (φ.isFlatConeBasis_flatW_flatV hp).2.2.1))
  have hf : φ.facetCone p =
      {x | ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
        x = c • (b • φ.flatV p) - d • (a • φ.flatW p)} := by
    rw [(φ.isFlatConeBasis_flatW_flatV hp).2.2.2]
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, d, hc, hd, hx⟩
      refine ⟨c / b, d / a, div_nonneg hc hb.le, div_nonneg hd ha.le, ?_⟩
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ ha.ne']
      exact hx
    · rintro ⟨c, d, hc, hd, hx⟩
      refine ⟨c * b, d * a, mul_nonneg hc hb.le, mul_nonneg hd ha.le, ?_⟩
      simpa only [smul_smul] using hx
  have hframe : M = qLinearEquiv he := by
    ext x
    rw [qLinearEquiv_apply]
    have hx : x = x 0 • pt 1 0 + x 1 • pt 0 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hx, map_add, map_smul, map_smul, hM0, hM1]
  have h := DualOne.normalForm_of_frame hp he hf
  rw [← hframe] at h
  exact ⟨_, h⟩

/-- The interior of the normalized facet cone is the open upper-left quadrant. -/
theorem sharpness_interior_upperLeftQuadrant :
    interior {z : Plane | z 0 ≤ 0 ∧ 0 ≤ z 1} =
      {z : Plane | z 0 < 0 ∧ 0 < z 1} := by
  ext z
  constructor
  · intro hz
    obtain ⟨t, ht, h0⟩ := exists_pos_add_smul_mem_of_mem_interior hz (pt 1 0)
    obtain ⟨s, hs, h1⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-pt 0 1)
    simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      pt_zero, pt_one, smul_eq_mul] at h0 h1
    constructor <;> linarith [h0.1, h1.2]
  · rintro ⟨h0, h1⟩
    exact DualOne.mem_interior_upperLeftQuadrant h0 h1

/-- The strict viscosity obstruction can be realized in area-preserving
coordinates that normalize the flat and facet cones. -/
theorem sharpness_normalized_obstruction_of_two_pairs
    (φ : PlanarNorm) (hφ : HasTwoFacetPairs φ) :
    ∃ (p : Plane) (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ) (p' : Plane),
      p ∈ φ.cornerSet ∧ LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧ 2 < R ∧
      p' ∈ (φ.compLinearEquiv M).cornerSet ∧
      interior ((φ.compLinearEquiv M).flatCone p') =
        {z : Plane | 0 < z 0 ∧ 0 < z 1} ∧
      interior ((φ.compLinearEquiv M).facetCone p') =
        {z : Plane | z 0 < 0 ∧ 0 < z 1} ∧
      ¬ IsViscositySubsolution φ.effHamiltonian (fun _ => 1)
        (M '' Metric.ball (0 : Plane) (1 / 4 : ℝ))
        (fun x => sharpnessLocalProfile R (M.symm x)) ∧
      ∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ 0 ∧
        TouchesFromAbove ψ (fun x => sharpnessLocalProfile R (M.symm x)) 0 ∧
        1 < φ.effHamiltonian (gradient ψ 0) := by
  obtain ⟨p, M, R, hp, hdet, hR, ⟨a, b, ha, hb, hM0, hM1⟩,
    hnot, ψ, hψ, htouch, hstrict⟩ := sharpness_profile_obstruction_of_two_pairs φ hφ
  obtain ⟨p', hp', hflat, hfacet⟩ :=
    sharpness_normalForm_of_scaled_axes φ M hp ha hb hM0 hM1
  refine ⟨p, M, R, p', hp, hdet, hR, hp', ?_, ?_, hnot, ψ, hψ, htouch, hstrict⟩
  · rw [hflat]
    exact interior_nonnegQuadrant
  · rw [hfacet, sharpness_interior_upperLeftQuadrant]

end ParetoPeeling
