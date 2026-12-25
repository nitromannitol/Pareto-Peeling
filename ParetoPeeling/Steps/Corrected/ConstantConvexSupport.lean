import ParetoPeeling.Statements.Thm11ConstantConvex

/-! # Support-function bounds for the constant-convex envelope -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- Every point of a compact set satisfies its support inequality. -/
theorem inner_le_constantConvexSupport {K : Set Plane} (hK : IsCompact K)
    (p : Plane) {x : Plane} (hx : x ∈ K) :
    ⟪p, x⟫_ℝ ≤ constantConvexSupport K p := by
  apply le_csSup (hK.bddAbove_image (continuous_const.inner continuous_id).continuousOn)
  exact ⟨x, hx, rfl⟩

/-- The support function is subadditive in its covector argument. -/
theorem constantConvexSupport_add_le {K : Set Plane} (hK : IsCompact K)
    (hne : K.Nonempty) (p q : Plane) :
    constantConvexSupport K (p + q) ≤ constantConvexSupport K p + constantConvexSupport K q := by
  apply csSup_le (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [inner_add_left]
  exact add_le_add (inner_le_constantConvexSupport hK p hx)
    (inner_le_constantConvexSupport hK q hx)

/-- The envelope is nonnegative at every point of the compact domain closure. -/
theorem constantConvexEnvelope_nonneg (φ : PlanarNorm) {U : Set Plane}
    (hU : Bornology.IsBounded U) (c : ℝ) {x : Plane} (hx : x ∈ closure U) :
    0 ≤ constantConvexEnvelope φ U c x := by
  apply mul_nonneg (Real.sqrt_nonneg _)
  apply Real.sInf_nonneg
  rintro _ ⟨p, _, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (inner_le_constantConvexSupport hU.isCompact_closure p hx))
    (Real.sqrt_nonneg _)

end ParetoPeeling
