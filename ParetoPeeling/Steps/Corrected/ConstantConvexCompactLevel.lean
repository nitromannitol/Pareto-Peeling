import ParetoPeeling.Steps.Corrected.ConstantConvexCoercive

/-! # Compact support-gap sublevel sets -/

open Set Metric
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The support function of a compact set is continuous in its covector. -/
theorem constantConvexSupport_continuous {K : Set Plane} (hK : IsCompact K) :
    Continuous (constantConvexSupport K) := by
  unfold constantConvexSupport
  exact hK.continuous_sSup (continuous_fst.inner continuous_snd)

/-- A closed level set of a continuous normalization, restricted to a
support-gap sublevel, is compact at an interior-ball point. -/
theorem isCompact_normalized_support_sublevel {K : Set Plane} (hK : IsCompact K)
    {x : Plane} {r : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ K)
    (g : Plane → ℝ) (hg : Continuous g) (B : ℝ) :
    IsCompact {p : Plane | g p = 1 ∧ constantConvexSupport K p - ⟪p, x⟫_ℝ ≤ B} := by
  have hclosed : IsClosed {p : Plane | g p = 1 ∧
      constantConvexSupport K p - ⟪p, x⟫_ℝ ≤ B} :=
    (isClosed_eq hg continuous_const).inter
      (isClosed_le ((constantConvexSupport_continuous hK).sub (continuous_id.inner continuous_const))
        continuous_const)
  refine (isCompact_closedBall (0 : Plane) (B / r)).of_isClosed_subset hclosed ?_
  intro p hp
  rw [mem_closedBall, dist_zero_right]
  apply (le_div_iff₀ hr).2
  have hgap := constantConvexSupport_gap_ge_of_closedBall_subset hK hr hball p
  nlinarith [hp.2]

end ParetoPeeling
