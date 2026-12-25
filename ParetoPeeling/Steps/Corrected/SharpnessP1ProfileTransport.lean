import ParetoPeeling.Steps.Corrected.SharpnessP1RelaxedTransport
import ParetoPeeling.Steps.Corrected.SharpnessP1Transport

/-! # Coordinate transport of local half-relaxed bounds -/

open Set

namespace ParetoPeeling

/-- Bounds for a normalized cloud transfer to its image under an invertible
linear frame. -/
theorem sharpnessP1_transport_relaxed_bounds
    (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane) (A : ℕ → Set Plane)
    (hfin : ∀ n, (A n).Finite) (V : Set Plane) (g : Plane → ℝ) (E : ℝ)
    (hbound : ∀ y ∈ V,
      (g y : EReal) ≤ lowerHalfRelaxedLimit
        (fun n => rescaledHeight (φ.compLinearEquiv M) n (M.symm '' A n)) y ∧
      upperHalfRelaxedLimit
        (fun n => rescaledHeight (φ.compLinearEquiv M) n (M.symm '' A n)) y ≤
        ((g y + E : ℝ) : EReal)) :
    ∀ x, M.symm x ∈ V →
      (g (M.symm x) : EReal) ≤ lowerHalfRelaxedLimit
        (fun n => rescaledHeight φ n (A n)) x ∧
      upperHalfRelaxedLimit (fun n => rescaledHeight φ n (A n)) x ≤
        ((g (M.symm x) + E : ℝ) : EReal) := by
  let T : Plane ≃L[ℝ] Plane := M.toContinuousLinearEquiv
  have h : ∀ n y, rescaledHeight (φ.compLinearEquiv M) n (M.symm '' A n) y =
      rescaledHeight φ n (A n) (T y) := by
    intro n y
    have h' := sharpness_rescaledHeight_comp_frame φ M (M.symm '' A n)
      ((hfin n).image M.symm) n y
    have heq : M '' (M.symm '' A n) = A n := by
      rw [Set.image_image]
      simp only [LinearEquiv.apply_symm_apply, Set.image_id']
    simpa only [heq, T, LinearEquiv.coe_toContinuousLinearEquiv'] using h'
  intro x hx
  have hlo := lowerHalfRelaxedLimit_comp_eq T h (M.symm x)
  have hup := sharpnessP1_upperHalfRelaxedLimit_comp_eq T h (M.symm x)
  have hb := hbound (M.symm x) hx
  simpa only [T, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.apply_symm_apply, ← hlo, ← hup] using hb

end ParetoPeeling
