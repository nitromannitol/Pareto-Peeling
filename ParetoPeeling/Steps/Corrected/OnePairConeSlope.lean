import ParetoPeeling.Proofs.Sec4.Prop43Conditional

/-! # Positive slopes on a flat cone

Positive derivatives along both generators give a uniform lower slope on the cone.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- A covector positive on both normalized generators is bounded below by a positive
multiple of the norm throughout the flat cone. -/
theorem onePair_positive_cone_slope {φ : PlanarNorm} {p ξ : Plane} (hp : p ∈ φ.cornerSet)
    (hv : 0 < ⟪ξ, φ.flatV p⟫_ℝ) (hw : 0 < ⟪ξ, φ.flatW p⟫_ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ q ∈ φ.flatCone p, μ * ‖q‖ ≤ ⟪ξ, q⟫_ℝ := by
  obtain ⟨hw1, hv1, hQ⟩ := isExtremalPair_flatCone hp
  refine ⟨min ⟪ξ, φ.flatV p⟫_ℝ ⟪ξ, φ.flatW p⟫_ℝ, lt_min hv hw, ?_⟩
  intro q hq
  apply Prop43Conditional.min_mul_norm_le_inner (ConeReduction.cross_flatW_flatV_pos hp).ne' hw1 hv1
    (le_of_lt (lt_min hv hw))
  rw [hQ] at hq
  exact hq

end ParetoPeeling
