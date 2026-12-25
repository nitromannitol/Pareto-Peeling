import ParetoPeeling.Steps.Corrected.ConstantConvexSupport

/-! # Coercivity of support gaps at interior points -/

open Set Metric
open scoped InnerProductSpace

namespace ParetoPeeling

/-- An interior ball gives a linear lower bound on the support gap. -/
theorem constantConvexSupport_gap_ge_of_closedBall_subset
    {K : Set Plane} (hK : IsCompact K) {x : Plane} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x r ⊆ K) (p : Plane) :
    r * ‖p‖ ≤ constantConvexSupport K p - ⟪p, x⟫_ℝ := by
  by_cases hp : p = 0
  · subst p
    have hx : x ∈ K := hball (mem_closedBall_self hr.le)
    have h := inner_le_constantConvexSupport hK (0 : Plane) hx
    simpa using h
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hscale : 0 ≤ r / ‖p‖ := div_nonneg hr.le hn.le
  have hy : x + (r / ‖p‖) • p ∈ K := by
    apply hball
    rw [mem_closedBall, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
    exact le_of_eq (div_mul_cancel₀ r hn.ne')
  have hs := inner_le_constantConvexSupport hK p hy
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hs
  have heq : (r / ‖p‖) * ‖p‖ ^ 2 = r * ‖p‖ := by
    field_simp
  rw [heq] at hs
  linarith

end ParetoPeeling
