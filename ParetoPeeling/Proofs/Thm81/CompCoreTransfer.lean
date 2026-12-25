import ParetoPeeling.Proofs.Thm81.CompCoreAlgebra
import ParetoPeeling.Statements.Thm81Replacement

/-! # Theorem 8.1 comparison core: transfer through a quadratic lower test

If a quadratic `w ↦ A + k * ‖w - c‖ ^ 2` lies below `b` on the whole space and touches it at a
point `z ∈ U`, then the supersolution property of `b` forces `1 ≤ H ((2 * k) • (z - c))`
(proof of the comparison: a lower test of the inf-convolution transfers to
`b` at a minimizing point `z ∈ U`). -/

open Set

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

theorem compCore_transfer_quadratic {H : Space d → ℝ} {U : Set (Space d)} {b : Space d → ℝ}
    (hb : IsPeelingSupersolution H U b) {z : Space d} (hz : z ∈ U) {A k : ℝ} {c : Space d}
    (hle : ∀ w : Space d, A + k * ‖w - c‖ ^ 2 ≤ b w) (heq : A + k * ‖z - c‖ ^ 2 = b z) :
    1 ≤ H ((2 * k) • (z - c)) := by
  have htouch : ∃ r > 0, (∀ y ∈ Metric.closedBall z r,
      (fun w : Space d => A + k * ‖w - c‖ ^ 2) y ≤ b y) ∧
      (fun w : Space d => A + k * ‖w - c‖ ^ 2) z = b z :=
    ⟨1, one_pos, fun y _ => hle y, heq⟩
  have h := hb.2.2.2.2.1.2 z hz _ (compCore_quadratic_isSmoothTestFunctionAt A k c z) htouch
  rwa [compCore_quadratic_gradient] at h

end ParetoPeeling.HigherDim
