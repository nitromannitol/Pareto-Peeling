import ParetoPeeling.Steps.Corrected.SharpnessProfile
import ParetoPeeling.Proofs.Sec3.NDSConsistency
import ParetoPeeling.Proofs.Sec2.Durier

/-! # Area-preserving coordinates for the sharpness construction

The axes follow the flat cone of one facet and their relative scale may be
chosen to align the diagonal with a prescribed interior cone direction.
-/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- Given two positive frame coefficients, independently scale the frame
vectors to give determinant one and preserve their chosen diagonal. -/
theorem sharpness_exists_area_preserving_frame {w v : Plane} (hc : 0 < cross w v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (M : Plane ≃ₗ[ℝ] Plane) (s : ℝ),
      0 < s ∧ LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧
      M (pt 1 0) = (s * a) • w ∧ M (pt 0 1) = (s * b) • v ∧
      M (pt 1 1) = s • (a • w + b • v) := by
  let J : ℝ := a * b * cross w v
  have hJ : 0 < J := mul_pos (mul_pos ha hb) hc
  let s : ℝ := (Real.sqrt J)⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hJ)
  have hs2 : (Real.sqrt J) ^ 2 = J := Real.sq_sqrt hJ.le
  have hsc : cross ((s * a) • w) ((s * b) • v) = 1 := by
    rw [cross_smul_left, cross_smul_right]
    dsimp [s]
    field_simp
    dsimp [J] at hs2
    nlinarith
  have hne : cross ((s * a) • w) ((s * b) • v) ≠ 0 := by rw [hsc]; norm_num
  let M : Plane ≃ₗ[ℝ] Plane := qLinearEquiv hne
  refine ⟨M, s, hs, ?_, ?_, ?_, ?_⟩
  · rw [show M = qLinearEquiv hne from rfl, det_qLinearEquiv, hsc]
  · simp [M, qLinearEquiv_apply]
  · simp [M, qLinearEquiv_apply]
  · simp only [M, qLinearEquiv_apply, pt_zero, pt_one, smul_add, smul_smul, one_mul]

/-- A planar linear map scales oriented area by its determinant. -/
theorem sharpness_cross_linear (M : Plane ≃ₗ[ℝ] Plane) (x y : Plane) :
    cross (M x) (M y) = LinearMap.det (M : Plane →ₗ[ℝ] Plane) * cross x y := by
  have hd : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = cross (M (pt 1 0)) (M (pt 0 1)) := by
    have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = pt 1 0 := by
      ext i
      fin_cases i <;> simp
    have h1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = pt 0 1 := by
      ext i
      fin_cases i <;> simp
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, cross, h0, h1]
    ring
  have hm (z : Plane) : M z = z 0 • M (pt 1 0) + z 1 • M (pt 0 1) := by
    have hz : z = z 0 • pt 1 0 + z 1 • pt 0 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
  rw [hd, hm x, hm y]
  simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- In an area-preserving frame, the transported contact covector pairs with
`y` as the oriented area of the frame diagonal and `y`. -/
theorem sharpness_transportedDirection_eq_cross (M : Plane ≃ₗ[ℝ] Plane)
    (hM : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1) (y : Plane) :
    ⟪sharpnessTransportedDirection M, y⟫_ℝ = cross (M (pt 1 1)) y := by
  rw [sharpness_transportedDirection_inner]
  have h := sharpness_cross_linear M (pt 1 1) (M.symm y)
  rw [hM, one_mul, M.apply_symm_apply] at h
  simp only [cross, pt_zero, pt_one, one_mul] at h
  unfold cross
  linarith

/-- Each point in the interior of a facet cone has strictly positive cross
product against both generators in their prescribed orientation. -/
theorem sharpness_cross_pos_of_mem_interior_facetCone (φ : PlanarNorm)
    {p z : Plane} (hp : p ∈ φ.cornerSet) (hz : z ∈ interior (φ.facetCone p)) :
    0 < cross (φ.flatV p) z ∧ 0 < cross (φ.flatW p) z := by
  have hpos := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  obtain ⟨t, ht, h1⟩ := exists_pos_add_smul_mem_of_mem_interior hz (φ.flatW p)
  obtain ⟨s, hs, h2⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-φ.flatV p)
  rw [φ.facetCone_eq_setOf_cross hp] at h1 h2
  simp only [Set.mem_setOf_eq] at h1 h2
  have e1 : cross (φ.flatV p) (z + t • φ.flatW p) =
      cross (φ.flatV p) z - t * cross (φ.flatW p) (φ.flatV p) := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e2 : cross (φ.flatW p) (z + s • -φ.flatV p) =
      cross (φ.flatW p) z - s * cross (φ.flatW p) (φ.flatV p) := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨by nlinarith [mul_pos ht hpos], by nlinarith [mul_pos hs hpos]⟩

/-- If the diagonal of an area-preserving frame points into a facet cone,
that facet gives a positive Hamiltonian term for the contact covector. -/
theorem sharpness_corner_pairing_of_diagonal (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) (hM : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1)
    {p : Plane} (hp : p ∈ φ.cornerSet)
    (hz : M (pt 1 1) ∈ interior (φ.facetCone p)) :
    0 < ⟪sharpnessTransportedDirection M, φ.flatV p⟫_ℝ *
      ⟪sharpnessTransportedDirection M, φ.flatW p⟫_ℝ := by
  obtain ⟨hv, hw⟩ := sharpness_cross_pos_of_mem_interior_facetCone φ hp hz
  rw [sharpness_transportedDirection_eq_cross M hM, sharpness_transportedDirection_eq_cross M hM,
    cross_comm (φ.flatV p), cross_comm (φ.flatW p)]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hv) (neg_neg_of_pos hw)

/-- A point in the interior of a distinct, non-opposite facet cone lies in
the interior of one of the two opposite flat cones. -/
theorem sharpness_facet_in_flatCone_or_neg (φ : PlanarNorm)
    {p q z : Plane} (hp : p ∈ φ.cornerSet)
    (hqp : q ≠ p) (hqnp : q ≠ -p) (hz : z ∈ interior (φ.facetCone q)) :
    z ∈ interior (φ.flatCone p) ∨ z ∈ interior (φ.flatCone (-p)) := by
  have hc : 0 < cross (φ.flatW p) (φ.flatV p) := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  have hnp : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.mpr hp
  have hz' : z ∈ interior (interior (φ.facetCone q)) := by simpa using hz
  let d : Plane := φ.flatV p - φ.flatW p
  have hnotpos : ¬ (0 ≤ cross (φ.flatV p) z ∧ 0 ≤ cross (φ.flatW p) z) := by
    rintro ⟨hv, hw⟩
    obtain ⟨t, ht, hqmem⟩ := exists_pos_add_smul_mem_of_mem_interior hz' d
    have hV : cross (φ.flatV p) (z + t • d) =
        cross (φ.flatV p) z + t * cross (φ.flatW p) (φ.flatV p) := by
      simp only [d, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hW : cross (φ.flatW p) (z + t • d) =
        cross (φ.flatW p) z + t * cross (φ.flatW p) (φ.flatV p) := by
      simp only [d, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hpmem : z + t • d ∈ interior (φ.facetCone p) := by
      apply Durier.setOf_cross_subset_interior_facetCone φ hp
      simp only [Set.mem_setOf_eq, hV, hW]
      exact ⟨by nlinarith [mul_pos ht hc], by nlinarith [mul_pos ht hc]⟩
    exact Set.disjoint_left.mp (φ.disjoint_interior_facetCone hqp.symm) hpmem hqmem
  have hnotneg : ¬ (cross (φ.flatV p) z ≤ 0 ∧ cross (φ.flatW p) z ≤ 0) := by
    rintro ⟨hv, hw⟩
    obtain ⟨t, ht, hqmem⟩ := exists_pos_add_smul_mem_of_mem_interior hz' (-d)
    have hV : cross (φ.flatV p) (z + t • -d) =
        cross (φ.flatV p) z - t * cross (φ.flatW p) (φ.flatV p) := by
      simp only [d, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hW : cross (φ.flatW p) (z + t • -d) =
        cross (φ.flatW p) z - t * cross (φ.flatW p) (φ.flatV p) := by
      simp only [d, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hpmem : z + t • -d ∈ interior (φ.facetCone (-p)) := by
      apply Durier.setOf_cross_subset_interior_facetCone φ hnp
      simp only [Set.mem_setOf_eq, (φ.flatW_neg_and_flatV_neg p).1,
        (φ.flatW_neg_and_flatV_neg p).2, cross_neg_left, hV, hW]
      exact ⟨by nlinarith [mul_pos ht hc], by nlinarith [mul_pos ht hc]⟩
    exact Set.disjoint_left.mp (φ.disjoint_interior_facetCone hqnp.symm) hpmem hqmem
  rcases lt_or_ge (cross (φ.flatV p) z) 0 with hv | hv
  · left
    apply Durier.setOf_cross_subset_interior_flatCone φ hp
    exact ⟨hv, lt_of_not_ge (fun hw => hnotneg ⟨hv.le, hw⟩)⟩
  · right
    have hw : cross (φ.flatW p) z < 0 := lt_of_not_ge (fun hw => hnotpos ⟨hv, hw⟩)
    have hv' : 0 < cross (φ.flatV p) z := lt_of_not_ge (fun hv' => hnotneg ⟨hv', hw.le⟩)
    apply Durier.setOf_cross_subset_interior_flatCone φ hnp
    simp only [Set.mem_setOf_eq, (φ.flatW_neg_and_flatV_neg p).1,
      (φ.flatW_neg_and_flatV_neg p).2, cross_neg_left]
    exact ⟨neg_neg_of_pos hv', neg_pos.mpr hw⟩

/-- Two opposite pairs of facets provide the cone overlap needed for the
sharpness construction. -/
theorem sharpness_exists_cone_overlap (φ : PlanarNorm) (hφ : HasTwoFacetPairs φ) :
    ∃ p q z : Plane, p ∈ φ.cornerSet ∧ q ∈ φ.cornerSet ∧
      z ∈ interior (φ.flatCone p) ∧ z ∈ interior (φ.facetCone q) := by
  obtain ⟨p, hp, q, hq, hqp, hqnp⟩ := hφ
  obtain ⟨z, hz⟩ := φ.interior_facetCone_nonempty hq
  rcases sharpness_facet_in_flatCone_or_neg φ hp hqp hqnp hz with hzflat | hzflat
  · exact ⟨p, q, z, hp, hq, hzflat, hz⟩
  · exact ⟨-p, q, z, PlanarNorm.neg_mem_cornerSet_iff.mpr hp, hq, hzflat, hz⟩

/-- An overlap between a flat cone and another facet cone gives an
area-preserving frame and the strict viscosity obstruction. -/
theorem sharpness_profile_obstruction_of_cone_overlap (φ : PlanarNorm)
    {p q z : Plane} (hp : p ∈ φ.cornerSet) (hq : q ∈ φ.cornerSet)
    (hzflat : z ∈ interior (φ.flatCone p)) (hzfacet : z ∈ interior (φ.facetCone q)) :
    ∃ (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ),
      LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧ 2 < R ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        M (pt 1 0) = a • φ.flatW p ∧ M (pt 0 1) = b • φ.flatV p) ∧
      ¬ IsViscositySubsolution φ.effHamiltonian (fun _ => 1)
        (M '' Metric.ball (0 : Plane) (1 / 4 : ℝ))
        (fun x => sharpnessLocalProfile R (M.symm x)) ∧
      ∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ 0 ∧
        TouchesFromAbove ψ (fun x => sharpnessLocalProfile R (M.symm x)) 0 ∧
        1 < φ.effHamiltonian (gradient ψ 0) := by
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
  have h0 : (0 : Plane) ∈ M '' Metric.ball (0 : Plane) (1 / 4 : ℝ) := by
    refine ⟨0, ?_, by simp⟩
    simp
  obtain ⟨R, hR, hnot, ψ, hψ, htouch, hstrict⟩ :=
    sharpness_profile_obstruction_of_corner φ M hq hpair h0
  exact ⟨M, R, hM, hR, ⟨s * a, s * b, mul_pos hs ha, mul_pos hs hb, hM0, hM1⟩,
    hnot, ψ, hψ, htouch, hstrict⟩

/-- For every norm with two opposite pairs of facets, the explicit profile
has the strict viscosity obstruction in area-preserving adapted coordinates. -/
theorem sharpness_profile_obstruction_of_two_pairs (φ : PlanarNorm) (hφ : HasTwoFacetPairs φ) :
    ∃ (p : Plane) (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ), p ∈ φ.cornerSet ∧
      LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧ 2 < R ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        M (pt 1 0) = a • φ.flatW p ∧ M (pt 0 1) = b • φ.flatV p) ∧
      ¬ IsViscositySubsolution φ.effHamiltonian (fun _ => 1)
        (M '' Metric.ball (0 : Plane) (1 / 4 : ℝ))
        (fun x => sharpnessLocalProfile R (M.symm x)) ∧
      ∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ 0 ∧
        TouchesFromAbove ψ (fun x => sharpnessLocalProfile R (M.symm x)) 0 ∧
        1 < φ.effHamiltonian (gradient ψ 0) := by
  obtain ⟨p, q, z, hp, hq, hzflat, hzfacet⟩ := sharpness_exists_cone_overlap φ hφ
  obtain ⟨M, R, hdet, hR, haxes, hnot, ψ, hψ, htouch, hstrict⟩ :=
    sharpness_profile_obstruction_of_cone_overlap φ hp hq hzflat hzfacet
  exact ⟨p, M, R, hp, hdet, hR, haxes, hnot, ψ, hψ, htouch, hstrict⟩

end ParetoPeeling
