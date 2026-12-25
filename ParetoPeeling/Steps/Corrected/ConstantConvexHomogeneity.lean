import ParetoPeeling.Steps.Corrected.ConstantConvexSupport
import ParetoPeeling.Proofs.Sec4.Comparison
import Mathlib.Data.Real.Pointwise

/-! # Homogeneity for the support envelope -/

open Set
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- Support functions are positively homogeneous. -/
theorem constantConvexSupport_smul_nonneg (K : Set Plane) (p : Plane)
    {t : ℝ} (ht : 0 ≤ t) :
    constantConvexSupport K (t • p) = t * constantConvexSupport K p := by
  unfold constantConvexSupport
  have himage : (fun y : Plane => ⟪t • p, y⟫_ℝ) '' K =
      t • ((fun y : Plane => ⟪p, y⟫_ℝ) '' K) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟪p, y⟫_ℝ, ⟨y, hy, rfl⟩, by simp [real_inner_smul_left]⟩
    · rintro ⟨v, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, by simp [real_inner_smul_left]⟩
  rw [himage, Real.sSup_smul_of_nonneg ht]
  rfl

/-- The square root of the effective Hamiltonian is positively homogeneous. -/
theorem PlanarNorm.sqrt_effHamiltonian_smul (φ : PlanarNorm) (p : Plane)
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt (φ.effHamiltonian (t • p)) = t * Real.sqrt (φ.effHamiltonian p) := by
  rw [φ.effHamiltonian_smul ht, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq (le_of_lt ht)]

/-- Every positive-Hamiltonian covector can be normalized without changing
its support gap divided by the square root of the Hamiltonian. -/
theorem exists_normalized_support_covector (φ : PlanarNorm) (K : Set Plane)
    (x p : Plane) (hp : 0 < φ.effHamiltonian p) :
    ∃ q : Plane, Real.sqrt (φ.effHamiltonian q) = 1 ∧
      constantConvexSupport K q - ⟪q, x⟫_ℝ =
        (constantConvexSupport K p - ⟪p, x⟫_ℝ) / Real.sqrt (φ.effHamiltonian p) := by
  have hs : 0 < Real.sqrt (φ.effHamiltonian p) := Real.sqrt_pos.2 hp
  refine ⟨(Real.sqrt (φ.effHamiltonian p))⁻¹ • p, ?_, ?_⟩
  · rw [φ.sqrt_effHamiltonian_smul p (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  · rw [constantConvexSupport_smul_nonneg K p (inv_nonneg.mpr hs.le), real_inner_smul_left]
    simp only [← mul_sub, div_eq_inv_mul]

end ParetoPeeling
