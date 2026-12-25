import ParetoPeeling.Steps.Corrected.ConstantConvexMinimizer

/-! # Positivity of the support envelope at interior points -/

open Set Metric
open scoped InnerProductSpace

namespace ParetoPeeling

/-- At an interior-ball point, the support envelope is strictly positive. -/
theorem constantConvexEnvelope_pos_of_closedBall_subset (φ : PlanarNorm)
    (hφ : φ.HasBoundaryFacet) {U : Set Plane} (hUb : Bornology.IsBounded U)
    {x : Plane} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hball : closedBall x r ⊆ closure U) : 0 < constantConvexEnvelope φ U c x := by
  obtain ⟨p, hp, hval, -⟩ := exists_constantConvexEnvelope_minimizer φ hφ hUb hr hball c
  have hzero : φ.effHamiltonian 0 = 0 := by
    have hs := φ.effHamiltonian_smul (show 0 < (2 : ℝ) by norm_num) (0 : Plane)
    simp only [smul_zero] at hs
    nlinarith
  have hpne : p ≠ 0 := by
    intro hp0
    rw [hp0, hzero, Real.sqrt_zero] at hp
    norm_num at hp
  have hgap := constantConvexSupport_gap_ge_of_closedBall_subset hUb.isCompact_closure hr hball p
  have hgap' : 0 < constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ :=
    lt_of_lt_of_le (mul_pos hr (norm_pos_iff.mpr hpne)) hgap
  rw [hval]
  exact mul_pos (Real.sqrt_pos.2 hc) hgap'

end ParetoPeeling
