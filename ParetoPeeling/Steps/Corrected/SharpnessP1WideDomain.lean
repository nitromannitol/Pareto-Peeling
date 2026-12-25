import ParetoPeeling.Steps.Corrected.SharpnessP1Geometry

/-! # Sharpness domains with sufficiently distant rational walls -/

open Set

namespace ParetoPeeling

/-- The sharpness domain with rational walls chosen sufficiently far apart
to dominate the core-chain bound for any positive wall-growth constant. -/
theorem sharpnessP1_domain_with_wide_rational_walls
    (φ : PlanarNorm) (hφ : HasTwoFacetPairs φ) (c : ℝ) (hc : 0 < c) :
    ∃ (p : Plane) (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ) (D : ℚ),
      p ∈ φ.cornerSet ∧ LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧
      2 < R ∧ 8 * (R + 1) < (D : ℝ) ∧
      2 * (R + 1) + 1 < c * ((D : ℝ) / 4) ∧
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
  obtain ⟨D, hDlarge⟩ := exists_rat_gt
    (max (8 * (R + 1)) ((2 * (R + 1) + 1) * 4 / c))
  have hD : 8 * (R + 1) < (D : ℝ) := lt_of_le_of_lt (le_max_left _ _) hDlarge
  have hwide : 2 * (R + 1) + 1 < c * ((D : ℝ) / 4) := by
    have h := lt_of_le_of_lt (le_max_right (8 * (R + 1)) _) hDlarge
    have h' := (div_lt_iff₀ hc).mp h
    nlinarith
  obtain ⟨ho, hbdd, hconn, hnconv, heff, hball⟩ :=
    sharpnessP1_image_source_geometry φ M p' hp' hflat hR hD
  exact ⟨p, M, R, D, hp, hdet, hR, hD, hwide, ⟨a, b, ha, hb, hM0, hM1⟩,
    ho, hbdd, hconn, hnconv, heff,
    sharpnessP1_image_orderHull_compatible φ M p hp ha hb hM0 hM1 _,
    hball, hnot, ψ, hψ, htouch, hstrict⟩


end ParetoPeeling
