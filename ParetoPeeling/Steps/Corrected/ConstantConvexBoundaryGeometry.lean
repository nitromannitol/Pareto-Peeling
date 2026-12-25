import ParetoPeeling.Steps.Corrected.ConstantConvexSeparation
import ParetoPeeling.Proofs.Sec7.DualOne

/-! # Flat-cone covectors at compatible boundary points -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The sum of the generators pairs strictly positively with each generator
of a flat cone. -/
theorem exists_flatCone_strict_covector (φ : PlanarNorm) {k : Plane} (hk : k ∈ φ.cornerSet) :
    ∃ q : Plane, 0 < ⟪q, φ.flatW k⟫_ℝ ∧ 0 < ⟪q, φ.flatV k⟫_ℝ := by
  obtain ⟨hw, hv, hc, -⟩ := φ.isFlatConeBasis_flatW_flatV hk
  have hd := (cross_sq_eq_and_abs_inner_lt hw hv hc).2.1
  refine ⟨φ.flatW k + φ.flatV k, ?_, ?_⟩
  · rw [inner_add_left, real_inner_self_eq_norm_sq, hw, one_pow,
      real_inner_comm (φ.flatW k) (φ.flatV k)]
    linarith
  · rw [inner_add_left, real_inner_self_eq_norm_sq, hv, one_pow]
    linarith

/-- A nonzero covector nonnegative on a flat cone is strictly positive on
at least one of its generators. -/
theorem flatCone_covector_strict_on_generator (φ : PlanarNorm) {k p : Plane}
    (hk : k ∈ φ.cornerSet) (hp : p ≠ 0)
    (hw : 0 ≤ ⟪p, φ.flatW k⟫_ℝ) (hv : 0 ≤ ⟪p, φ.flatV k⟫_ℝ) :
    0 < ⟪p, φ.flatW k⟫_ℝ ∨ 0 < ⟪p, φ.flatV k⟫_ℝ := by
  by_contra h
  push Not at h
  have hw0 : ⟪p, φ.flatW k⟫_ℝ = 0 := le_antisymm h.1 hw
  have hv0 : ⟪p, φ.flatV k⟫_ℝ = 0 := le_antisymm h.2 hv
  exact hp (DualOne.eq_zero_of_inner_eq_zero (φ.isFlatConeBasis_flatW_flatV hk).2.2.1.ne' hw0 hv0)

end ParetoPeeling
