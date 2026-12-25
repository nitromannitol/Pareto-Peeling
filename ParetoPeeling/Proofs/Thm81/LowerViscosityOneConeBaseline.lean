import ParetoPeeling.Defs.HigherDim

/-! # The one-active-cone lower test (A1): first-order lower bound for a differentiable test

A function differentiable at `x0` lies above its first-order expansion at `x0`, up to an arbitrary
multiple `ε ‖y - x0‖`, on a small ball about `x0`. -/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- A differentiable function is bounded below by its first-order expansion, up to `ε ‖y - x0‖`,
on a ball about the base point. -/
theorem oneCone_first_order {ψ : Space d → ℝ} {x0 : Space d} (hψ : DifferentiableAt ℝ ψ x0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x0 r,
      ψ x0 + ⟪gradient ψ x0, y - x0⟫_ℝ - ε * ‖y - x0‖ ≤ ψ y := by
  have hlo := hψ.hasFDerivAt.isLittleO
  have hb := hlo.def hε
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨r, hr, hball⟩ := hb
  refine ⟨r, hr, fun y hy => ?_⟩
  have h := hball hy
  have hfd : fderiv ℝ ψ x0 (y - x0) = ⟪gradient ψ x0, y - x0⟫_ℝ := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hfd] at h
  have hnorm : ‖ψ y - ψ x0 - ⟪gradient ψ x0, y - x0⟫_ℝ‖ ≤ ε * ‖y - x0‖ := by
    simpa using h
  have hle := neg_abs_le (ψ y - ψ x0 - ⟪gradient ψ x0, y - x0⟫_ℝ)
  rw [← Real.norm_eq_abs] at hle
  linarith

end ParetoPeeling.HigherDim
