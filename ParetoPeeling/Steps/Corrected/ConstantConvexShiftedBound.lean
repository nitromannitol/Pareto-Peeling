import ParetoPeeling.Steps.Corrected.ConstantConvexMovingLimsup
import ParetoPeeling.Steps.Corrected.ConstantConvexMovingCone

/-! # Support estimates at a moving vertex -/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise InnerProductSpace Topology

namespace ParetoPeeling

universe u

/-- The simultaneous simplex bound applies to any convergent sequence after
shifting the cone vertex by an arbitrary positive amount. -/
theorem ae_constant_convergent_height_shifted_bound (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (c : ℝ) (hc : 0 < c) (hconst : ∀ x ∈ U, f x = c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ p ∈ φ.cornerSet, ∀ ξ x : Plane, ∀ y : ℕ → Plane,
      0 < ⟪ξ, φ.flatW p⟫_ℝ → 0 < ⟪ξ, φ.flatV p⟫_ℝ →
      0 ≤ constantConvexSupport (closure U) ξ - ⟪ξ, x⟫_ℝ →
      Tendsto y atTop (𝓝 x) → ∀ t : ℝ, 0 < t →
      let a := x - t • (φ.flatW p + φ.flatV p)
      limsup (fun n : ℕ => (height φ (X n ω) (y n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        (ENNReal.ofReal (cross (φ.flatW (-p)) (φ.flatV (-p)) * c) /
          ENNReal.ofReal
            ((⟪ξ, φ.flatW p⟫_ℝ / (constantConvexSupport (closure U) ξ - ⟪ξ, a⟫_ℝ)) *
             (⟪ξ, φ.flatV p⟫_ℝ / (constantConvexSupport (closure U) ξ - ⟪ξ, a⟫_ℝ)))) ^
          (1 / 2 : ℝ) := by
  filter_upwards [ae_constant_moving_height_support_bound hI φ U f hU hUb hf c hc hconst Ω P X hX]
    with ω hω
  intro p hp ξ x y ha hb hd hy t ht
  dsimp only
  have hd' : 0 < constantConvexSupport (closure U) ξ -
      ⟪ξ, x - t • (φ.flatW p + φ.flatV p)⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right, inner_add_right]
    nlinarith [mul_pos ht (add_pos ha hb)]
  exact hω p hp ξ (x - t • (φ.flatW p + φ.flatV p)) y ha hb hd'
    (eventually_mem_shifted_flatCone hp hy ht)

end ParetoPeeling
