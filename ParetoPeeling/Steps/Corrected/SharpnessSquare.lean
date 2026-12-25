import ParetoPeeling.Steps.Corrected.SharpnessNormalized
import ParetoPeeling.Steps.Corrected.SharpnessHullComparison

/-! # Compatible square in adapted coordinates -/

open Set
open scoped Pointwise

namespace ParetoPeeling

/-- At each boundary point the square is supported by one of the two
opposite normalized flat cones. -/
theorem sharpness_square_support_pair (φ : PlanarNorm) (p : Plane)
    (hflat : φ.flatCone p = upperRightQuadrant) :
    ∀ x₀ ∈ frontier Prop43Refutation.domain,
      φ.flatCone p ∈ supportingCones Prop43Refutation.domain x₀ ∨
      φ.flatCone (-p) ∈ supportingCones Prop43Refutation.domain x₀ := by
  have hflat' : φ.flatCone p = {q : Plane | 0 ≤ q 0 ∧ 0 ≤ q 1} := hflat
  have hneg : φ.flatCone (-p) = {q : Plane | q 0 ≤ 0 ∧ q 1 ≤ 0} := by
    rw [PlanarNorm.flatCone_neg, hflat']
    ext q
    simp only [Set.mem_neg, Set.mem_setOf_eq, PiLp.neg_apply, le_neg, neg_zero]
  intro x₀ hx₀
  have hfr : ∀ z ∈ closure Prop43Refutation.domain, z ∉ Prop43Refutation.domain →
      z ∈ frontier Prop43Refutation.domain := fun z hz hz' => by
    rw [Prop43Refutation.isOpen_domain.frontier_eq]
    exact ⟨hz, hz'⟩
  rw [Prop43Refutation.isOpen_domain.frontier_eq] at hx₀
  obtain ⟨hcl, hnot⟩ := hx₀
  obtain ⟨h0, h1⟩ := Prop43Refutation.closure_domain_subset hcl
  have h0' := abs_le.1 h0
  have h1' := abs_le.1 h1
  have hcases : (x₀ 0 = 20 ∨ x₀ 1 = 20) ∨ (x₀ 0 = -20 ∨ x₀ 1 = -20) := by
    by_contra h
    push Not at h
    exact hnot ⟨abs_lt.2 ⟨lt_of_le_of_ne h0'.1 (Ne.symm h.2.1),
      lt_of_le_of_ne h0'.2 h.1.1⟩,
      abs_lt.2 ⟨lt_of_le_of_ne h1'.1 (Ne.symm h.2.2),
        lt_of_le_of_ne h1'.2 h.1.2⟩⟩
  rcases hcases with hc | hc
  · left
    refine ⟨?_, ⟨⟨0, ?_, add_zero x₀⟩, hcl⟩, ?_⟩
    · rw [hflat']; exact Prop43Refutation.isConvexCone_UR
    · rw [hflat']; exact ⟨le_rfl, le_rfl⟩
    · rintro z ⟨⟨q, hq, rfl⟩, hzcl⟩
      rw [hflat'] at hq
      refine hfr _ hzcl fun hd => ?_
      obtain ⟨hd0, hd1⟩ := hd
      have e0 : (x₀ +ᵥ q) 0 = x₀ 0 + q 0 := rfl
      have e1 : (x₀ +ᵥ q) 1 = x₀ 1 + q 1 := rfl
      rw [e0] at hd0
      rw [e1] at hd1
      rcases hc with hc | hc
      · linarith [le_abs_self (x₀ 0 + q 0), hq.1]
      · linarith [le_abs_self (x₀ 1 + q 1), hq.2]
  · right
    refine ⟨?_, ⟨⟨0, ?_, add_zero x₀⟩, hcl⟩, ?_⟩
    · rw [hneg]; exact Prop43Refutation.isConvexCone_LL
    · rw [hneg]; exact ⟨le_rfl, le_rfl⟩
    · rintro z ⟨⟨q, hq, rfl⟩, hzcl⟩
      rw [hneg] at hq
      refine hfr _ hzcl fun hd => ?_
      obtain ⟨hd0, hd1⟩ := hd
      have e0 : (x₀ +ᵥ q) 0 = x₀ 0 + q 0 := rfl
      have e1 : (x₀ +ᵥ q) 1 = x₀ 1 + q 1 := rfl
      rw [e0] at hd0
      rw [e1] at hd1
      rcases hc with hc | hc
      · linarith [neg_abs_le (x₀ 0 + q 0), hq.1]
      · linarith [neg_abs_le (x₀ 1 + q 1), hq.2]

/-- A norm whose flat cone is the upper-right quadrant is compatible with
the square used for the sharpness counterexample. -/
theorem sharpness_square_compatible (φ : PlanarNorm) (p : Plane)
    (hp : p ∈ φ.cornerSet) (hflat : φ.flatCone p = upperRightQuadrant) :
    IsCompatible φ Prop43Refutation.domain := by
  intro x hx
  rcases sharpness_square_support_pair φ p hflat x hx with h | h
  · exact ⟨φ.flatCone p, h, p, hp, le_rfl⟩
  · exact ⟨φ.flatCone (-p), h, -p, PlanarNorm.neg_mem_cornerSet_iff.2 hp, le_rfl⟩

/-- The normalized square has all the deterministic domain properties
required by the convex sharpness construction. -/
theorem sharpness_square_domain (φ : PlanarNorm) (p : Plane)
    (hp : p ∈ φ.cornerSet) (hflat : φ.flatCone p = upperRightQuadrant) :
    IsOpen Prop43Refutation.domain ∧ Bornology.IsBounded Prop43Refutation.domain ∧
      Convex ℝ Prop43Refutation.domain ∧ IsParetoEfficient φ Prop43Refutation.domain ∧
      IsCompatible φ Prop43Refutation.domain := by
  exact ⟨Prop43Refutation.isOpen_domain, Prop43Refutation.isBounded_domain,
    Prop43Refutation.convex_domain,
    lemma41 thm21 φ _ Prop43Refutation.isOpen_domain Prop43Refutation.isBounded_domain
      Prop43Refutation.convex_domain,
    sharpness_square_compatible φ p hp hflat⟩

/-- Two facet pairs give a single area-preserving frame in which the square
is compatible, the four-quadrant height comparison holds, and the profile
has a strict viscosity obstruction. -/
theorem sharpness_square_frame_of_two_pairs (φ : PlanarNorm) (hφ : HasTwoFacetPairs φ) :
    ∃ (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ) (p' : Plane),
      LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧ 2 < R ∧
      p' ∈ (φ.compLinearEquiv M).cornerSet ∧
      IsOpen Prop43Refutation.domain ∧ Bornology.IsBounded Prop43Refutation.domain ∧
      Convex ℝ Prop43Refutation.domain ∧
      IsParetoEfficient (φ.compLinearEquiv M) Prop43Refutation.domain ∧
      IsCompatible (φ.compLinearEquiv M) Prop43Refutation.domain ∧
      (∀ A : Set Plane, A.Finite → ∀ x : Plane,
        height Lemma23Counterexample.ellOne A x ≤ height (φ.compLinearEquiv M) A x) ∧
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
  obtain ⟨hopen, hbounded, hconvex, hefficient, hcompatible⟩ :=
    sharpness_square_domain (φ.compLinearEquiv M) p' hp' hflat
  have hflatInterior : interior ((φ.compLinearEquiv M).flatCone p') =
      {z : Plane | 0 < z 0 ∧ 0 < z 1} := by
    rw [hflat]
    exact interior_nonnegQuadrant
  have hfacetInterior : interior ((φ.compLinearEquiv M).facetCone p') =
      {z : Plane | z 0 < 0 ∧ 0 < z 1} := by
    rw [hfacet, sharpness_interior_upperLeftQuadrant]
  exact ⟨M, R, p', hdet, hR, hp', hopen, hbounded, hconvex, hefficient, hcompatible,
    fun A hA x => sharpness_adapted_height_le _ p' hp' hflatInterior hfacetInterior A hA x,
    hnot, ψ, hψ, htouch, hstrict⟩

end ParetoPeeling
