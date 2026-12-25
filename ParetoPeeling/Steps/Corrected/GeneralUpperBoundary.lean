import ParetoPeeling.Steps.Corrected.GeneralPathwiseLimit

/-! # Exterior vanishing of the upper half-relaxed limit -/

open Set Filter Metric

namespace ParetoPeeling

/-- Vanishing of every approximation outside the domain and of the upper
half-relaxed limit on the frontier gives vanishing on the entire exterior. -/
theorem upperHalfRelaxedLimit_eq_zero_of_exterior
    {U : Set Plane} {u : ℕ → Plane → ℝ}
    (hnonneg : ∀ n, 1 ≤ n → ∀ x, 0 ≤ u n x)
    (hzero : ∀ n x, x ∉ U → u n x = 0)
    (hfrontier : ∀ x ∈ frontier U, upperHalfRelaxedLimit u x = 0) :
    ∀ x ∉ U, upperHalfRelaxedLimit u x = 0 := by
  intro x hx
  by_cases hcl : x ∈ closure U
  · exact hfrontier x ⟨hcl, fun hi => hx (interior_subset hi)⟩
  · have hopen : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hopen x hcl
    have hlow : (0 : EReal) ≤ upperHalfRelaxedLimit u x :=
      (le_lowerHalfRelaxedLimit_of_le (fun n hn y => EReal.coe_nonneg.mpr (hnonneg n hn y)) x).trans
        (lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x)
    apply le_antisymm _ hlow
    apply (upperHalfRelaxedLimit_le_relaxedSup (half_pos hr)).trans
    unfold relaxedSup
    refine iSup₂_le fun n hn => iSup₂_le fun y hy => ?_
    have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hyball : y ∈ ball x r := by
      rw [mem_ball, dist_eq_norm]
      linarith [norm_nonneg (y - x)]
    have hyU : y ∉ U := fun hyU => hrball hyball (subset_closure hyU)
    rw [hzero n y hyU]
    exact le_rfl

end ParetoPeeling
