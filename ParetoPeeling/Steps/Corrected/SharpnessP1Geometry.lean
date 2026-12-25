import ParetoPeeling.Steps.Corrected.SharpnessSourceConnected

/-! # Transport of the sharpness domain -/

open Set

namespace ParetoPeeling

/-- Pareto efficiency is invariant under invertible linear changes of coordinates. -/
theorem sharpnessP1_image_efficient (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane)
    (U : Set Plane) (hU : IsParetoEfficient (φ.compLinearEquiv M) U) :
    IsParetoEfficient φ (M '' U) := by
  let T : Plane ≃ₜ Plane := M.toContinuousLinearEquiv.toHomeomorph
  have hcl : M '' closure U = closure (M '' U) := T.image_closure U
  have h : paretoHull φ (M '' closure U) =
      M '' paretoHull (φ.compLinearEquiv M) (closure U) := by
    have hh := lemma23HullStep (φ.compLinearEquiv M) (closure U) M
    have hn : paretoHull ((φ.compLinearEquiv M).compLinearEquiv M.symm) (M '' closure U) =
        paretoHull φ (M '' closure U) := by
      ext z
      simp only [paretoHull, Set.mem_setOf_eq, PlanarNorm.compLinearEquiv_apply,
        M.apply_symm_apply]
    rwa [hn] at hh
  change interior (paretoHull φ (closure (M '' U))) = M '' U
  rw [← hcl, h]
  have hi : interior (M '' paretoHull (φ.compLinearEquiv M) (closure U)) =
      M '' interior (paretoHull (φ.compLinearEquiv M) (closure U)) :=
    (T.image_interior _).symm
  rw [hi, hU]

/-- The basic topological and Pareto properties of the normalized source domain
survive transport through an invertible linear frame. -/
theorem sharpnessP1_image_source_geometry (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane)
    (p : Plane) (hp : p ∈ (φ.compLinearEquiv M).cornerSet)
    (hflat : (φ.compLinearEquiv M).flatCone p = upperRightQuadrant)
    {R D : ℝ} (hR : 2 < R) (hD : 8 * (R + 1) < D) :
    let U := sharpnessOrderHull (sharpnessSource R D)
    IsOpen (M '' U) ∧ Bornology.IsBounded (M '' U) ∧
    IsConnected (M '' U) ∧ ¬ Convex ℝ (M '' U) ∧
    IsParetoEfficient φ (M '' U) ∧
    M '' Metric.ball (0 : Plane) (1 / 4 : ℝ) ⊆ M '' U := by
  dsimp only
  obtain ⟨ho, hb, hc, hnc, he, _, hball⟩ :=
    sharpnessOrderHull_source_domain (φ.compLinearEquiv M) p hp hflat hR hD
  let T : Plane ≃L[ℝ] Plane := M.toContinuousLinearEquiv
  refine ⟨T.isOpenMap _ ho, T.lipschitz.isBounded_image hb,
    hc.image M T.continuous.continuousOn, ?_, sharpnessP1_image_efficient φ M _ he,
    ?_⟩
  · intro himage
    apply hnc
    have h := himage.linear_image M.symm.toLinearMap
    have heq : M.symm '' (M '' sharpnessOrderHull (sharpnessSource R D)) =
        sharpnessOrderHull (sharpnessSource R D) := by
      ext x
      simp only [Set.mem_image, LinearEquiv.symm_apply_eq]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩
        have : z = x := M.injective hzx
        simpa [this] using hz
      · intro hx
        exact ⟨M x, ⟨x, hx, rfl⟩, rfl⟩
    change Convex ℝ (M.symm '' (M '' sharpnessOrderHull (sharpnessSource R D))) at h
    rw [heq] at h
    exact h
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hball hy, rfl⟩

/-- At each boundary point of an order hull, one of the two opposite
quadrants is a supporting cone. -/
theorem sharpnessP1_orderHull_support_pair (K : Set Plane) (x : Plane)
    (hx : x ∈ frontier (sharpnessOrderHull K)) :
    upperRightQuadrant ∈ supportingCones (sharpnessOrderHull K) x ∨
      -upperRightQuadrant ∈ supportingCones (sharpnessOrderHull K) x := by
  have hneg : -upperRightQuadrant = {q : Plane | q 0 ≤ 0 ∧ q 1 ≤ 0} := by
    ext q
    simp only [upperRightQuadrant, Set.mem_neg, Set.mem_setOf_eq, PiLp.neg_apply,
      le_neg, neg_zero]
  rw [(sharpnessOrderHull_isOpen K).frontier_eq] at hx
  obtain ⟨hcl, hnot⟩ := hx
  rcases sharpnessOrderHull_missing K hnot with hne | hsw
  · left
    refine ⟨Prop43Refutation.isConvexCone_UR, ⟨⟨0, ⟨le_rfl, le_rfl⟩, add_zero x⟩, hcl⟩, ?_⟩
    rintro y ⟨⟨q, hq, rfl⟩, hycl⟩
    rw [(sharpnessOrderHull_isOpen K).frontier_eq]
    refine ⟨hycl, ?_⟩
    rintro ⟨_, ⟨z, hz, hz0, hz1⟩⟩
    apply hne z hz
    change x 0 + q 0 < z 0 at hz0
    change x 1 + q 1 < z 1 at hz1
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · right
    rw [hneg]
    refine ⟨Prop43Refutation.isConvexCone_LL, ⟨⟨0, ⟨le_rfl, le_rfl⟩, add_zero x⟩, hcl⟩, ?_⟩
    rintro y ⟨⟨q, hq, rfl⟩, hycl⟩
    rw [(sharpnessOrderHull_isOpen K).frontier_eq]
    refine ⟨hycl, ?_⟩
    rintro ⟨⟨z, hz, hz0, hz1⟩, _⟩
    apply hsw z hz
    change z 0 < x 0 + q 0 at hz0
    change z 1 < x 1 + q 1 at hz1
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- The adapted linear frame transports compatibility of an order hull. -/
theorem sharpnessP1_image_orderHull_compatible (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) (p : Plane) (hp : p ∈ φ.cornerSet)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hM0 : M (pt 1 0) = a • φ.flatW p)
    (hM1 : M (pt 0 1) = b • φ.flatV p) (K : Set Plane) :
    IsCompatible φ (M '' sharpnessOrderHull K) := by
  have hcone : M '' upperRightQuadrant = φ.flatCone p :=
    sharpness_image_quadrant φ M p ha hb hM0 hM1
  have hneg : M '' (-upperRightQuadrant) = φ.flatCone (-p) := by
    rw [PlanarNorm.flatCone_neg, ← hcone]
    rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg, Set.image_image, Set.image_image]
    congr 1
    funext x
    simp
  let T : Plane ≃ₜ Plane := M.toContinuousLinearEquiv.toHomeomorph
  have hfr : M '' frontier (sharpnessOrderHull K) = frontier (M '' sharpnessOrderHull K) :=
    T.image_frontier _
  intro y hy
  rw [← hfr] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rcases sharpnessP1_orderHull_support_pair K x hx with hs | hs
  · have hs' := sharpness_supportingCone_image M (sharpnessOrderHull K) _ x hs
    rw [hcone] at hs'
    exact ⟨φ.flatCone p, hs', p, hp, le_rfl⟩
  · have hs' := sharpness_supportingCone_image M (sharpnessOrderHull K) _ x hs
    rw [hneg] at hs'
    exact ⟨φ.flatCone (-p), hs', -p, PlanarNorm.neg_mem_cornerSet_iff.2 hp, le_rfl⟩

/-- The full deterministic domain and viscosity obstruction for Theorem L,
with the normalized frame retained for the chain argument. -/
theorem sharpnessP1_domain_of_two_pairs (φ : PlanarNorm) (hφ : HasTwoFacetPairs φ) :
    ∃ (p : Plane) (M : Plane ≃ₗ[ℝ] Plane) (R D : ℝ),
      p ∈ φ.cornerSet ∧ LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧
      2 < R ∧ 8 * (R + 1) < D ∧
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        M (pt 1 0) = a • φ.flatW p ∧ M (pt 0 1) = b • φ.flatV p) ∧
      let U := M '' sharpnessOrderHull (sharpnessSource R D)
      IsOpen U ∧ Bornology.IsBounded U ∧ IsConnected U ∧ ¬ Convex ℝ U ∧
      IsParetoEfficient φ U ∧ IsCompatible φ U ∧
      M '' Metric.ball (0 : Plane) (1 / 4 : ℝ) ⊆ U ∧
      ¬ IsViscositySubsolution φ.effHamiltonian (fun _ => 1)
        (M '' Metric.ball (0 : Plane) (1 / 4 : ℝ))
        (fun x => sharpnessLocalProfile R (M.symm x)) ∧
      ∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ 0 ∧
        TouchesFromAbove ψ (fun x => sharpnessLocalProfile R (M.symm x)) 0 ∧
        1 < φ.effHamiltonian (gradient ψ 0) := by
  obtain ⟨p, M, R, hp, hdet, hR, ⟨a, b, ha, hb, hM0, hM1⟩,
    hnot, ψ, hψ, htouch, hstrict⟩ := sharpness_profile_obstruction_of_two_pairs φ hφ
  obtain ⟨p', hp', hflat, _⟩ := sharpness_normalForm_of_scaled_axes φ M hp ha hb hM0 hM1
  let D : ℝ := 8 * (R + 1) + 1
  have hD : 8 * (R + 1) < D := by dsimp [D]; linarith
  obtain ⟨ho, hbdd, hconn, hnconv, heff, hball⟩ :=
    sharpnessP1_image_source_geometry φ M p' hp' hflat hR hD
  exact ⟨p, M, R, D, hp, hdet, hR, hD, ⟨a, b, ha, hb, hM0, hM1⟩,
    ho, hbdd, hconn, hnconv, heff,
    sharpnessP1_image_orderHull_compatible φ M p hp ha hb hM0 hM1 _,
    hball, hnot, ψ, hψ, htouch, hstrict⟩

end ParetoPeeling
