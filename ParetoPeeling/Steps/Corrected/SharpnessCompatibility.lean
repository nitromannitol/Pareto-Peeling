import ParetoPeeling.Steps.Corrected.SharpnessAffine

/-! # Transporting supporting cones through the sharpness frame -/

open Set
open scoped Pointwise

namespace ParetoPeeling

/-- A linear equivalence carries supporting cones to supporting cones. -/
theorem sharpness_supportingCone_image (M : Plane ≃ₗ[ℝ] Plane)
    (U Q : Set Plane) (x : Plane) (hQ : Q ∈ supportingCones U x) :
    M '' Q ∈ supportingCones (M '' U) (M x) := by
  let T : Plane ≃ₜ Plane := M.toContinuousLinearEquiv.toHomeomorph
  have hcl : M '' closure U = closure (M '' U) := by
    simpa only [T, ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquiv'] using T.image_closure U
  have hfr : M '' frontier U = frontier (M '' U) := by
    simpa only [T, ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquiv'] using T.image_frontier U
  obtain ⟨⟨hc, hzero, hsmul⟩, hcontact, hboundary⟩ := hQ
  refine ⟨⟨hc.linear_image M.toLinearMap, ⟨0, hzero, by simp⟩, ?_⟩, ?_, ?_⟩
  · intro c hc x' hx'
    obtain ⟨q, hq, rfl⟩ := hx'
    exact ⟨c • q, hsmul c hc q hq, by simp⟩
  · refine ⟨⟨0, ⟨0, hzero, by simp⟩, by simp⟩, ?_⟩
    rw [← hcl]
    exact ⟨x, hcontact.2, rfl⟩
  · rintro y ⟨⟨q, ⟨q', hq', rfl⟩, rfl⟩, hycl⟩
    change M x + M q' ∈ closure (M '' U) at hycl
    have hxq : x + q' ∈ closure U := by
      apply M.injective.mem_set_image.mp
      rw [hcl]
      simpa only [map_add] using hycl
    have hyfr : x + q' ∈ frontier U := hboundary ⟨⟨q', hq', rfl⟩, hxq⟩
    rw [← hfr]
    exact ⟨x + q', hyfr, by simp⟩

/-- Positive multiples of the flat-cone generators carry the normalized
quadrant onto the original flat cone. -/
theorem sharpness_image_quadrant (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane)
    (p : Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hM0 : M (pt 1 0) = a • φ.flatW p)
    (hM1 : M (pt 0 1) = b • φ.flatV p) :
    M '' upperRightQuadrant = φ.flatCone p := by
  have hzrep (z : Plane) : z = z 0 • pt 1 0 + z 1 • pt 0 1 := by
    ext i
    fin_cases i <;> simp
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change 0 ≤ z 0 ∧ 0 ≤ z 1 at hz
    change ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧
      M z = c • φ.flatW p + d • φ.flatV p
    refine ⟨z 0 * a, z 1 * b, mul_nonneg hz.1 ha.le, mul_nonneg hz.2 hb.le, ?_⟩
    conv_lhs => rw [hzrep z, map_add, map_smul, map_smul, hM0, hM1]
    simp only [smul_smul]
  · rintro ⟨c, d, hc, hd, rfl⟩
    refine ⟨pt (c / a) (d / b), ⟨div_nonneg hc ha.le, div_nonneg hd hb.le⟩, ?_⟩
    rw [hzrep (pt (c / a) (d / b)), map_add, map_smul, map_smul, hM0, hM1]
    simp only [pt_zero, pt_one, smul_smul, div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']

/-- The adapted image square is compatible with the original norm. -/
theorem sharpness_image_square_compatible (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane)
    (p : Plane) (hp : p ∈ φ.cornerSet) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hM0 : M (pt 1 0) = a • φ.flatW p)
    (hM1 : M (pt 0 1) = b • φ.flatV p) :
    IsCompatible φ (M '' Prop43Refutation.domain) := by
  obtain ⟨p', _, hflat, _⟩ := sharpness_normalForm_of_scaled_axes φ M hp ha hb hM0 hM1
  have hcone : M '' (φ.compLinearEquiv M).flatCone p' = φ.flatCone p := by
    rw [hflat]
    exact sharpness_image_quadrant φ M p ha hb hM0 hM1
  have hneg : M '' (φ.compLinearEquiv M).flatCone (-p') = φ.flatCone (-p) := by
    rw [PlanarNorm.flatCone_neg, PlanarNorm.flatCone_neg, ← hcone]
    rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg, Set.image_image, Set.image_image]
    congr 1
    funext x
    simp
  let T : Plane ≃ₜ Plane := M.toContinuousLinearEquiv.toHomeomorph
  have hfr : M '' frontier Prop43Refutation.domain = frontier (M '' Prop43Refutation.domain) := by
    simpa only [T, ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquiv'] using T.image_frontier Prop43Refutation.domain
  intro y hy
  rw [← hfr] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rcases sharpness_square_support_pair (φ.compLinearEquiv M) p' hflat x hx with hs | hs
  · have hs' := sharpness_supportingCone_image M Prop43Refutation.domain _ x hs
    rw [hcone] at hs'
    exact ⟨φ.flatCone p, hs', p, hp, le_rfl⟩
  · have hs' := sharpness_supportingCone_image M Prop43Refutation.domain _ x hs
    rw [hneg] at hs'
    exact ⟨φ.flatCone (-p), hs', -p, PlanarNorm.neg_mem_cornerSet_iff.2 hp, le_rfl⟩

/-- Two facet pairs give an area-preserving square that is Pareto efficient
and compatible with the original norm, together with a strict local
viscosity obstruction in the same coordinates. -/
theorem sharpness_image_square_of_two_pairs (φ : PlanarNorm) (hφ : HasTwoFacetPairs φ) :
    ∃ (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ),
      LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧ 2 < R ∧
      IsOpen (M '' Prop43Refutation.domain) ∧
      Bornology.IsBounded (M '' Prop43Refutation.domain) ∧
      Convex ℝ (M '' Prop43Refutation.domain) ∧
      IsParetoEfficient φ (M '' Prop43Refutation.domain) ∧
      IsCompatible φ (M '' Prop43Refutation.domain) ∧
      ¬ IsViscositySubsolution φ.effHamiltonian (fun _ => 1)
        (M '' Metric.ball (0 : Plane) (1 / 4 : ℝ))
        (fun x => sharpnessLocalProfile R (M.symm x)) ∧
      ∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ 0 ∧
        TouchesFromAbove ψ (fun x => sharpnessLocalProfile R (M.symm x)) 0 ∧
        1 < φ.effHamiltonian (gradient ψ 0) := by
  obtain ⟨p, M, R, hp, hdet, hR, ⟨a, b, ha, hb, hM0, hM1⟩,
    hnot, ψ, hψ, htouch, hstrict⟩ := sharpness_profile_obstruction_of_two_pairs φ hφ
  obtain ⟨ho, hbdd, hc, he⟩ := sharpness_image_square_geometry φ M
  exact ⟨M, R, hdet, hR, ho, hbdd, hc, he,
    sharpness_image_square_compatible φ M p hp ha hb hM0 hM1,
    hnot, ψ, hψ, htouch, hstrict⟩

end ParetoPeeling
