import ParetoPeeling.Steps.Corrected.OnePairConeSlope

/-! # Local cone cap from an upper test

The affine upper estimate and positivity of the cone slope bound the high points in a
shrinking simplex. The bound is valid for the actual finite-cloud function at one index.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- A high point below a nearby query satisfies the scalar inequality defining the
local simplex cap, once the local affine upper estimate holds at that point. -/
theorem onePair_cap_inner_bound {φ : PlanarNorm} {p ξ x₀ y z : Plane} {μ θ τ η m uz : ℝ}
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hθμ : θ ≤ μ / 2)
    (hθD : θ * (4 + μ + 2 * ‖ξ‖ + μ) ≤ μ * τ / 4)
    (hcoercive : ∀ q ∈ φ.flatCone p, μ * ‖q‖ ≤ ⟪ξ, q⟫_ℝ)
    (hcone : y - z ∈ φ.flatCone p) (hnear : ‖y - x₀‖ ≤ η)
    (hlower : m - η ≤ uz)
    (hupper : uz < m + ⟪ξ, z - x₀⟫_ℝ + θ * ‖z - x₀‖ + τ * η / 4)
    (hη'η : τ * η / 4 ≤ η) :
    ⟪ξ, x₀ - z⟫_ℝ ≤ η * (1 + τ / 2) := by
  have hI'b : -(‖ξ‖ * ‖y - x₀‖) ≤ ⟪ξ, x₀ - y⟫_ℝ := by
    have h6 := neg_abs_le ⟪ξ, x₀ - y⟫_ℝ
    have h7 := abs_real_inner_le_norm ξ (x₀ - y)
    rw [norm_sub_rev] at h7
    linarith
  have hIsplit : ⟪ξ, x₀ - z⟫_ℝ = ⟪ξ, y - z⟫_ℝ + ⟪ξ, x₀ - y⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    abel
  have hnz : ‖z - x₀‖ ≤ ‖y - z‖ + ‖y - x₀‖ := by
    calc ‖z - x₀‖ = ‖(y - x₀) - (y - z)‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖y - z‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have hT : ⟪ξ, x₀ - z⟫_ℝ < η + τ * η / 4 + θ * ‖z - x₀‖ := by
    rw [inner_sub_right] at hupper ⊢
    linarith
  exact Prop43Conditional.inner_le_of_taylor hμ hθ hθμ hθD (norm_nonneg ξ) (norm_nonneg (y - z))
    (norm_nonneg (y - x₀)) hnear hη'η rfl (hcoercive (y - z) hcone) hI'b hIsplit hnz hT

/-- A high point behind a nearby query lies in the fixed enlarged simplex in flat-cone
coordinates. The simplex contains moving queries through the parameter `κ`. -/
theorem onePair_mem_simplex_of_contact_bound {φ : PlanarNorm} {p ξ x₀ y z : Plane}
    {μ θ τ η m uz κ : ℝ} (hp : p ∈ φ.cornerSet)
    (hμ : 0 < μ) (hθ : 0 ≤ θ) (hθμ : θ ≤ μ / 2)
    (hθD : θ * (4 + μ + 2 * ‖ξ‖ + μ) ≤ μ * τ / 4)
    (hcoercive : ∀ q ∈ φ.flatCone p, μ * ‖q‖ ≤ ⟪ξ, q⟫_ℝ)
    (hcone : y - z ∈ φ.flatCone p) (hnear : ‖y - x₀‖ ≤ η)
    (hlower : m - η ≤ uz)
    (hupper : uz < m + ⟪ξ, z - x₀⟫_ℝ + θ * ‖z - x₀‖ + τ * η / 4)
    (hη'η : τ * η / 4 ≤ η) (hh : 0 < η * (1 + τ))
    (hy0 : (qLinearMap (φ.flatW p) (φ.flatV p) (y - x₀)) 0 ≤ κ)
    (hy1 : (qLinearMap (φ.flatW p) (φ.flatV p) (y - x₀)) 1 ≤ κ)
    (hκ : κ * (⟪ξ, φ.flatV p⟫_ℝ + ⟪ξ, φ.flatW p⟫_ℝ) ≤ η * τ / 2) :
    qLinearMap (φ.flatW p) (φ.flatV p) z ∈
      (qLinearMap (φ.flatW p) (φ.flatV p) x₀ + pt κ κ) +ᵥ
        ndsSimplex (pt (⟪ξ, φ.flatW p⟫_ℝ / (η * (1 + τ)))
          (⟪ξ, φ.flatV p⟫_ℝ / (η * (1 + τ)))) := by
  have hI := onePair_cap_inner_bound hμ hθ hθμ hθD hcoercive hcone hnear hlower hupper hη'η
  refine Prop43Conditional.mem_simplex (ConeReduction.cross_flatW_flatV_pos hp).ne' hh ?_ hy0 hy1 ?_
  · exact hcone
  · nlinarith

end ParetoPeeling
