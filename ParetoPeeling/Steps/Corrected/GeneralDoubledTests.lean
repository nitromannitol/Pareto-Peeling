import ParetoPeeling.Steps.Corrected.GeneralInfDifferentiable
import ParetoPeeling.Infra.Comparison

/-! # Test functions at doubled-variable contacts -/

open Set Metric
open scoped InnerProductSpace

namespace ParetoPeeling

/-- A maximum of `a(x) - lam * b(y) - (t/2) |x-y|²` supplies a smooth upper
test for `a` and a smooth lower test for `b`, with gradients related by the
positive scale factor `lam`. -/
theorem doubled_maximum_tests {a b : Plane → ℝ} {x y : Plane} {lam t : ℝ}
    (hlam : 0 < lam)
    (hmax : ∀ x' y' : Plane,
      a x' - lam * b y' - t / 2 * ‖x' - y'‖ ^ 2 ≤
        a x - lam * b y - t / 2 * ‖x - y‖ ^ 2) :
    ∃ ψ χ : Plane → ℝ,
      IsSmoothTestFunctionAt ψ x ∧ TouchesFromAbove ψ a x ∧
      gradient ψ x = t • (x - y) ∧
      IsSmoothTestFunctionAt χ y ∧ TouchesFromBelow χ b y ∧
      gradient χ y = (t / lam) • (x - y) := by
  let ψ : Plane → ℝ := fun z => (a x - t / 2 * ‖x - y‖ ^ 2) + t / 2 * ‖z - y‖ ^ 2
  let χ : Plane → ℝ := fun z => (b y + (t / lam) / 2 * ‖x - y‖ ^ 2) +
    (-(t / lam)) / 2 * ‖z - x‖ ^ 2
  refine ⟨ψ, χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isSmoothTestFunctionAt_const_add_mul_norm_sub_sq _ _ _ _
  · refine ⟨1, zero_lt_one, ?_, ?_⟩
    · intro z hz
      have h := hmax z y
      dsimp [ψ]
      linarith
    · dsimp [ψ]; ring
  · exact (hasGradientAt_const_add_mul_norm_sub_sq _ _ _ _).gradient
  · exact isSmoothTestFunctionAt_const_add_mul_norm_sub_sq _ _ _ _
  · refine ⟨1, zero_lt_one, ?_, ?_⟩
    · intro z hz
      have h := hmax x z
      dsimp [χ]
      rw [norm_sub_rev z x]
      apply le_of_mul_le_mul_left ?_ hlam
      have h' : lam * (b y + (t / lam) / 2 * ‖x - y‖ ^ 2 +
          (-(t / lam)) / 2 * ‖x - z‖ ^ 2) ≤ lam * b z := by
        field_simp
        nlinarith
      exact h'
    · dsimp [χ]
      rw [norm_sub_rev y x]
      ring
  · rw [(hasGradientAt_const_add_mul_norm_sub_sq _ _ _ _).gradient]
    rw [neg_smul, ← smul_neg, neg_sub]

/-- A lower contact at an inf-convolution maximum gives its derivative at the
contact point. -/
theorem doubled_maximum_infConvolution_hasFDerivAt {a b : Plane → ℝ}
    {x y : Plane} {lam t ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    (hb : ∀ z, 0 ≤ b z) (hlsc : LowerSemicontinuous b)
    (hmax : ∀ x' y' : Plane,
      a x' - lam * generalInfConvolution b ε y' - t / 2 * ‖x' - y'‖ ^ 2 ≤
        a x - lam * generalInfConvolution b ε y - t / 2 * ‖x - y‖ ^ 2) :
    ∃ ψ χ : Plane → ℝ,
      IsSmoothTestFunctionAt ψ x ∧ TouchesFromAbove ψ a x ∧
      gradient ψ x = t • (x - y) ∧
      IsSmoothTestFunctionAt χ y ∧ TouchesFromBelow χ (generalInfConvolution b ε) y ∧
      gradient χ y = (t / lam) • (x - y) ∧
      HasFDerivAt (generalInfConvolution b ε) (fderiv ℝ χ y) y := by
  obtain ⟨ψ, χ, hψ, hψt, hψg, hχ, hχt, hχg⟩ := doubled_maximum_tests hlam hmax
  exact ⟨ψ, χ, hψ, hψt, hψg, hχ, hχt, hχg,
    generalInfConvolution_hasFDerivAt_of_lowerTest hb hlsc hε hχ hχt⟩

end ParetoPeeling
