import ParetoPeeling.Steps.Corrected.SharpnessCoordinates

/-! # An adapted frame with the explicit strict profile test -/

open Set Metric

namespace ParetoPeeling

/-- Two facet pairs give an area-preserving adapted frame for which the
affine upper test of the sharpness profile is strictly supercritical. -/
theorem sharpnessP1_strict_frame_of_two_pairs (φ : PlanarNorm) (hφ : HasTwoFacetPairs φ) :
    ∃ (p : Plane) (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ), p ∈ φ.cornerSet ∧
      LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧ 2 < R ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        M (pt 1 0) = a • φ.flatW p ∧ M (pt 0 1) = b • φ.flatV p) ∧
      1 < φ.effHamiltonian (gradient (fun x => sharpnessProfileTest R (M.symm x)) 0) := by
  obtain ⟨p, q, z, hp, hq, hzflat, hzfacet⟩ := sharpness_exists_cone_overlap φ hφ
  have hc : 0 < cross (φ.flatW p) (φ.flatV p) := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  obtain ⟨hv, hw⟩ := Durier.cross_lt_of_mem_interior_flatCone φ hp hzflat
  let a : ℝ := cross z (φ.flatV p) / cross (φ.flatW p) (φ.flatV p)
  let b : ℝ := cross (φ.flatW p) z / cross (φ.flatW p) (φ.flatV p)
  have ha : 0 < a := div_pos (by rw [cross_comm]; linarith) hc
  have hb : 0 < b := div_pos hw hc
  have hz : z = a • φ.flatW p + b • φ.flatV p := eq_cross_div_smul_add hc.ne' z
  obtain ⟨M, s, hs, hM, hM0, hM1, hdiag⟩ := sharpness_exists_area_preserving_frame hc ha hb
  have hz' : M (pt 1 1) ∈ interior (φ.facetCone q) := by
    rw [← hz] at hdiag
    rw [hdiag]
    apply Durier.setOf_cross_subset_interior_facetCone φ hq
    simp only [Set.mem_setOf_eq, cross_smul_right]
    obtain ⟨h1, h2⟩ := sharpness_cross_pos_of_mem_interior_facetCone φ hq hzfacet
    exact ⟨mul_pos hs h1, mul_pos hs h2⟩
  have hpair := sharpness_corner_pairing_of_diagonal φ M hM hq hz'
  obtain ⟨R, hR, hstrict⟩ := sharpness_exists_strict_profile_contact_of_corner φ M hq hpair
  exact ⟨p, M, R, hp, hM, hR,
    ⟨s * a, s * b, mul_pos hs ha, mul_pos hs hb, hM0, hM1⟩, hstrict⟩

end ParetoPeeling
