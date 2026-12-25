import ParetoPeeling.Proofs.Thm81.ConeGapPartTaylor

/-! # Theorem 8.1: the Taylor and gradient-gap estimate of the cone-gap test

Part (d) of the sub-steps of `Thm81ConeGapAE` (the cone-gap lemma): the form
of `coneGapPartTaylor_holds` for points of closed balls about the test point. -/

open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

/-- The Taylor and gradient-gap estimate: for a smooth test function `psi` at `x` whose gradient
is strictly negative on `K \ {0}` for a closed cone `K`, there is `r > 0` such that
`psi z ≤ psi y + (1 - eps) ⟪∇psi(x), z - y⟫` for all `y, z` in the closed ball of radius `r`
about `x` with `z - y ∈ K`. The hypothesis `eps < 1` is not needed for this bound. -/
theorem coneGap_taylor {d : ℕ} {K : Set (Space d)} (hKc : IsClosed K)
    (hKs : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K)
    {psi : Space d → ℝ} {x : Space d} (hpsi : IsSmoothTestFunctionAt psi x)
    (hneg : ∀ q ∈ K, q ≠ 0 → ⟪gradient psi x, q⟫_ℝ < 0)
    {eps : ℝ} (he0 : 0 < eps) (_he1 : eps < 1) :
    ∃ r > 0, ∀ y ∈ Metric.closedBall x r, ∀ z ∈ Metric.closedBall x r, z - y ∈ K →
      psi z ≤ psi y + (1 - eps) * ⟪gradient psi x, z - y⟫_ℝ := by
  obtain ⟨r, hr, h⟩ := coneGapPartTaylor_holds _ psi x hpsi K hKc hKs hneg eps he0
  have hr3 : 0 < r / 3 := div_pos hr three_pos
  refine ⟨r / 3, hr3, ?_⟩
  intro y hy z hz hzy
  have hyr' : dist y x ≤ r / 3 := Metric.mem_closedBall.mp hy
  have hzr : dist z x ≤ r / 3 := Metric.mem_closedBall.mp hz
  have hyr : dist y x < r := lt_of_le_of_lt hyr' (by linarith)
  have hq : ‖z - y‖ < r := by
    rw [← dist_eq_norm]
    calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ = dist z x + dist y x := by rw [dist_comm x y]
      _ < r := by linarith
  have key := h y (Metric.mem_ball.mpr hyr) (z - y) hzy hq
  have hyz : y + (z - y) = z := by abel
  rw [hyz] at key
  exact key

end ParetoPeeling.HigherDim
