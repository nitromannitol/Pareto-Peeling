import ParetoPeeling.Steps.Corrected.ConstantConvexTriangle

/-! # Supporting-line bound by a simplex chain -/

open Set
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- A supporting-line simplex bounds the peeling height of every finite cloud
contained in the compact set. This is a pointwise deterministic estimate, valid
also when the query point belongs to the cloud. -/
theorem height_le_support_simplex_chain {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) {K A : Set Plane} (hK : IsCompact K)
    (hA : A.Finite) (hAK : A ⊆ K) (ξ x : Plane)
    (hd : 0 < constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ) :
    height φ A x ≤ longestChain
      ((qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) x +ᵥ
        ndsSimplex (pt (⟪ξ, φ.flatW p⟫_ℝ / (constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ))
          (⟪ξ, φ.flatV p⟫_ℝ / (constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ)))) ∩
        (qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) '' A)) := by
  refine (height_le_outward_opposite_coordinate_chain hA hp x).trans (longestChain_mono ?_)
  rintro _ ⟨z, ⟨hzA, hzQ⟩, rfl⟩
  exact ⟨outward_cone_image_subset_simplex hp hK ξ x hd ⟨z, ⟨hAK hzA, hzQ⟩, rfl⟩,
    ⟨z, hzA, rfl⟩⟩

end ParetoPeeling
