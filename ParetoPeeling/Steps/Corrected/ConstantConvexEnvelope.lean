import ParetoPeeling.Steps.Corrected.ConstantConvexSupport

/-! # Pointwise bounds for the constant-convex envelope -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- Each covector with positive Hamiltonian gives an upper bound for the
support-function envelope on the domain closure. The nonnegativity of the
support gaps supplies the lower bound needed for the real infimum. -/
theorem constantConvexEnvelope_le (φ : PlanarNorm) {U : Set Plane}
    (hU : Bornology.IsBounded U) (c : ℝ) {x : Plane} (hx : x ∈ closure U)
    {p : Plane} (hp : 0 < φ.effHamiltonian p) :
    constantConvexEnvelope φ U c x ≤ Real.sqrt c *
      ((constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ) / Real.sqrt (φ.effHamiltonian p)) := by
  unfold constantConvexEnvelope
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (inner_le_constantConvexSupport hU.isCompact_closure q hx))
      (Real.sqrt_nonneg _)
  · exact ⟨p, hp, rfl⟩

end ParetoPeeling
