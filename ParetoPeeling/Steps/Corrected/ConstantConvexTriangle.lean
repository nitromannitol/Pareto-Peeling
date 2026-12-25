import ParetoPeeling.Steps.Corrected.ConstantConvexSupport
import ParetoPeeling.Steps.Corrected.ConstantConvexReverse

/-! # Supporting-line triangles in opposite-cone coordinates -/

open Set
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- A supporting line cuts the outward flat cone into a triangle. In the
coordinates of the opposite cone this triangle lies in a translated sorting
simplex, with parameters equal to the two support slopes divided by the gap. -/
theorem outward_cone_image_subset_simplex {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) {K : Set Plane} (hK : IsCompact K)
    (ξ x : Plane)
    (hd : 0 < constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ) :
    qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) '' (K ∩ (x +ᵥ φ.flatCone p)) ⊆
      (qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) x +ᵥ
        ndsSimplex (pt (⟪ξ, φ.flatW p⟫_ℝ / (constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ))
          (⟪ξ, φ.flatV p⟫_ℝ / (constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ)))) := by
  rintro _ ⟨z, ⟨hzK, hzQ⟩, rfl⟩
  obtain ⟨q, ⟨s, t, hs, ht, hq⟩, hz⟩ := hzQ
  have hz' : z = x + (s • φ.flatW p + t • φ.flatV p) := by
    rw [← hz, hq]
    rfl
  have hgap := inner_le_constantConvexSupport hK ξ hzK
  rw [hz', inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hgap
  have hst : s * ⟪ξ, φ.flatW p⟫_ℝ + t * ⟪ξ, φ.flatV p⟫_ℝ ≤
      constantConvexSupport K ξ - ⟪ξ, x⟫_ℝ := by linarith
  have hneg := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) p
  have hnp : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.mpr hp
  have hc := cross_flatW_flatV_ne_zero hnp
  have hadd (a b : Plane) :
      qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) (a + b) =
        qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) a +
          qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) b := by
    rw [← coe_qLinearEquiv_symm hc, map_add]
  have hcoords : qLinearMap (φ.flatW (-p)) (φ.flatV (-p))
      (s • φ.flatW p + t • φ.flatV p) = pt (-s) (-t) := by
    have heq : s • φ.flatW p + t • φ.flatV p =
        (-s) • φ.flatW (-p) + (-t) • φ.flatV (-p) := by simp [hneg.1, hneg.2]
    rw [heq, qLinearMap_smul_add_smul hc]
  refine ⟨pt (-s) (-t), ?_, ?_⟩
  · simp only [ndsSimplex, mem_setOf_eq, pt_zero, pt_one, neg_nonpos]
    refine ⟨hs, ht, ?_⟩
    rw [inner_eq_coord]
    simp only [pt_zero, pt_one]
    have := (div_le_one hd).2 hst
    rw [add_div] at this
    simp only [neg_mul, ← mul_div_assoc, neg_div]
    linarith
  · rw [hz', hadd, hcoords]
    rfl

end ParetoPeeling
