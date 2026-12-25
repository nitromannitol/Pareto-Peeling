import ParetoPeeling.Steps.Corrected.ConstantConvexTriangleChain

/-! # A common supporting simplex for moving vertices -/

open Set
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- Every height based in a translated outward cone is bounded by the same
supporting-line simplex chain, based at the cone's vertex. -/
theorem height_le_common_support_simplex_chain {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) {K A : Set Plane} (hK : IsCompact K)
    (hA : A.Finite) (hAK : A ⊆ K) (ξ x y : Plane)
    (hy : y ∈ x +ᵥ φ.flatCone p)
    (hd : 0 < constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ) :
    height φ A y ≤ longestChain
      ((qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) x +ᵥ
        ndsSimplex (pt (⟪ξ, φ.flatW p⟫_ℝ / (constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ))
          (⟪ξ, φ.flatV p⟫_ℝ / (constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ)))) ∩
        (qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) '' A)) := by
  refine (height_le_outward_opposite_coordinate_chain hA hp y).trans (longestChain_mono ?_)
  rintro _ ⟨z, ⟨hzA, hzQ⟩, rfl⟩
  have hzQ' : z ∈ x +ᵥ φ.flatCone p := by
    rw [mem_vadd_set_iff_sub_mem] at hy hzQ ⊢
    have h := (isConvexCone_flatCone φ p).add_mem hy hzQ
    convert h using 1
    abel
  exact ⟨outward_cone_image_subset_simplex hp hK ξ x hd ⟨z, ⟨hAK hzA, hzQ'⟩, rfl⟩,
    ⟨z, hzA, rfl⟩⟩

end ParetoPeeling
