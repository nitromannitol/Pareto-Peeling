import ParetoPeeling.Statements.Thm81Replacement

/-! # Second-order Taylor bound for smooth test functions (two-active-cone case)

For a smooth test function `ψ` at `x0`, the remainder of its first-order expansion at `x0` is
bounded by a constant times the square of the displacement, for small displacements. The proof
uses that the derivative of a smooth function is locally Lipschitz, and the mean value inequality
for the remainder on the closed ball of radius `‖v‖`. -/

open MeasureTheory Filter Set Topology Metric

namespace ParetoPeeling.HigherDim

theorem taylor_two_of_isSmoothTestFunctionAt {d : ℕ} {ψ : Space d → ℝ} {x0 : Space d}
    (hψ : IsSmoothTestFunctionAt ψ x0) :
    ∃ L ρ : ℝ, 0 < ρ ∧ ∀ v : Space d, ‖v‖ < ρ →
      |ψ (x0 + v) - ψ x0 - fderiv ℝ ψ x0 v| ≤ L * ‖v‖ ^ 2 := by
  obtain ⟨V, hV, hcd⟩ := hψ
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ ψ) x0 :=
    (hcd.contDiffAt hV).fderiv_right (m := 1) (by norm_cast)
  obtain ⟨K, t, ht, hLip⟩ := hfd.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht hV)
  refine ⟨(K : ℝ), ρ, hρ, fun v hv => ?_⟩
  set G : Space d → ℝ := fun y => ψ y - fderiv ℝ ψ x0 (y - x0) with hGdef
  have hsub : closedBall x0 ‖v‖ ⊆ ball x0 ρ := fun y hy => lt_of_le_of_lt hy hv
  have hdiff : ∀ y ∈ closedBall x0 ‖v‖, DifferentiableAt ℝ ψ y := by
    intro y hy
    have hyV : V ∈ 𝓝 y :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hsub hy))
        (fun z hz => (hball hz).2)
    exact (hcd.contDiffAt hyV).differentiableAt (by simp)
  have hL : ∀ y : Space d,
      HasFDerivAt (fun z : Space d => fderiv ℝ ψ x0 (z - x0)) (fderiv ℝ ψ x0) y := by
    intro y
    have h3 := (fderiv ℝ ψ x0).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x0)
    exact h3.congr_fderiv (by ext w; simp)
  have hGdiff : ∀ y ∈ closedBall x0 ‖v‖, DifferentiableAt ℝ G y := by
    intro y hy
    exact ((hdiff y hy).hasFDerivAt.sub (hL y)).differentiableAt
  have hGbound : ∀ y ∈ closedBall x0 ‖v‖, ‖fderiv ℝ G y‖ ≤ (K : ℝ) * ‖v‖ := by
    intro y hy
    have hG' : HasFDerivAt G (fderiv ℝ ψ y - fderiv ℝ ψ x0) y :=
      (hdiff y hy).hasFDerivAt.sub (hL y)
    rw [hG'.fderiv]
    have hyb : y ∈ ball x0 ρ := hsub hy
    have hlip := hLip.dist_le_mul y (hball hyb).1 x0 (hball (mem_ball_self hρ)).1
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hd : ‖y - x0‖ ≤ ‖v‖ := by
      have hy' := hy
      rw [mem_closedBall, dist_eq_norm] at hy'
      exact hy'
    exact hlip.trans (mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg K))
  have hxv : x0 + v ∈ closedBall x0 ‖v‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hmv := (convex_closedBall x0 ‖v‖).norm_image_sub_le_of_norm_fderiv_le hGdiff hGbound
    (mem_closedBall_self (norm_nonneg v)) hxv
  have hGv : G (x0 + v) - G x0 = ψ (x0 + v) - ψ x0 - fderiv ℝ ψ x0 v := by
    show (ψ (x0 + v) - fderiv ℝ ψ x0 (x0 + v - x0)) - (ψ x0 - fderiv ℝ ψ x0 (x0 - x0)) = _
    rw [add_sub_cancel_left, sub_self, map_zero]
    ring
  have hnv : ‖x0 + v - x0‖ = ‖v‖ := by rw [add_sub_cancel_left]
  rw [hGv] at hmv
  rw [hnv] at hmv
  rw [← Real.norm_eq_abs]
  calc ‖ψ (x0 + v) - ψ x0 - fderiv ℝ ψ x0 v‖
      ≤ (K : ℝ) * ‖v‖ * ‖v‖ := hmv
    _ = (K : ℝ) * ‖v‖ ^ 2 := by ring

end ParetoPeeling.HigherDim
