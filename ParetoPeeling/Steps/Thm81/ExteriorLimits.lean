import ParetoPeeling.Steps.Thm81.EfficientBoundary
import ParetoPeeling.Steps.Thm81.UpperHalfRelaxed

/-! Exterior values of half-relaxed peeling limits. -/

open Set Filter Topology Metric

namespace ParetoPeeling.HigherDim

/-- Nonnegative sequences have nonnegative lower half-relaxed limits. -/
theorem lowerHalfRelaxedLimit_nonneg {d : ℕ} {u : ℕ → Space d → ℝ}
    (hu : ∀ n x, 0 ≤ u n x) (x : Space d) : 0 ≤ lowerHalfRelaxedLimit u x := by
  have h : (0 : EReal) ≤ relaxedInf u 1 x := by
    refine le_iInf₂ fun n _ => le_iInf₂ fun y _ => ?_
    exact EReal.coe_nonneg.mpr (hu n y)
  exact h.trans (relaxedInf_le_lowerHalfRelaxedLimit zero_lt_one)

/-- The half-relaxed limits of rescaled clouds supported in an efficient
domain's closure vanish in the open exterior of that closure. -/
theorem peeling_halfRelaxedLimits_eq_zero_outside_closure {d : ℕ}
    {U : Set (Space d)} (hEff : IsParetoEfficient linfNorm U)
    (A : ℕ → Set (Space d)) (hA : ∀ n, A n ⊆ closure U)
    {x : Space d} (hx : x ∉ closure U) :
    upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (A n)) x = 0 ∧
    lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (A n)) x = 0 := by
  let u : ℕ → Space d → ℝ := fun n => rescaledHeight linfNorm n (A n)
  have hu : ∀ n y, 0 ≤ u n y := by
    intro n y
    dsimp [u, rescaledHeight, heightReal]
    positivity
  have hl : 0 ≤ lowerHalfRelaxedLimit u x := lowerHalfRelaxedLimit_nonneg hu x
  have hm : lowerHalfRelaxedLimit u x ≤ upperHalfRelaxedLimit u x :=
    lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x
  have hmem : (closure U)ᶜ ∈ nhds x := isClosed_closure.isOpen_compl.mem_nhds hx
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp hmem
  have hsup : relaxedSup u (r / 2) x ≤ 0 := by
    refine iSup₂_le fun n hn => iSup₂_le fun y hy => ?_
    have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hyball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hyU : y ∉ U := fun hyU => hrball hyball (subset_closure hyU)
    have hyzero : u n y = 0 := rescaledHeight_eq_zero_outside_efficient hEff (hA n) hyU n
    simp [hyzero]
  have hu0 : upperHalfRelaxedLimit u x ≤ 0 :=
    (upperHalfRelaxedLimit_le_relaxedSup (half_pos hr)).trans hsup
  exact ⟨le_antisymm hu0 (hl.trans hm), le_antisymm (hm.trans hu0) hl⟩

end ParetoPeeling.HigherDim
