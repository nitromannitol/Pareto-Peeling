import ParetoPeeling.Steps.Corrected.SharpnessProfile
import ParetoPeeling.Infra.HalfRelaxed

/-! # Selecting a strict upper contact near a profile contact -/

open Set Filter Metric
open scoped ContDiff Topology

namespace ParetoPeeling

/-- A semicontinuous function trapped within `E` of a profile has an upper
contact with a quadratic perturbation of any smooth profile majorant. -/
theorem sharpnessP1_select_upper_contact
    (g ψ : Plane → ℝ) (w : Plane → EReal) {r E : ℝ}
    (hr : 0 < r) (hE : E < r ^ 2)
    (hψ : ContDiff ℝ ∞ ψ) (hw : UpperSemicontinuous w)
    (hmajor : ∀ x ∈ closedBall (0 : Plane) r, g x ≤ ψ x)
    (heq : g 0 = ψ 0)
    (hbound : ∀ x ∈ closedBall (0 : Plane) r,
      (g x : EReal) ≤ w x ∧ w x ≤ ((g x + E : ℝ) : EReal)) :
    ∃ x ∈ ball (0 : Plane) r, ∃ c : ℝ,
      ‖x‖ ^ 2 ≤ E ∧ IsSmoothTestFunctionAt (fun y => ψ y + ‖y‖ ^ 2 + c) x ∧
      TouchesFromAboveEReal (fun y => ψ y + ‖y‖ ^ 2 + c) w x := by
  let K : Set Plane := closedBall 0 r
  have hfin : ∀ x ∈ K, w x = ((w x).toReal : EReal) := fun x hx =>
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound x hx).2)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hbound x hx).1)).symm
  have hv : ∀ x ∈ K, g x ≤ (w x).toReal ∧ (w x).toReal ≤ g x + E := by
    intro x hx
    have h := hbound x hx
    rw [hfin x hx] at h
    exact ⟨EReal.coe_le_coe_iff.1 h.1, EReal.coe_le_coe_iff.1 h.2⟩
  have hvusc : UpperSemicontinuousOn (fun x => (w x).toReal) K := by
    intro x hx t ht
    have hwx : w x < (t : EReal) := by rw [hfin x hx]; exact EReal.coe_lt_coe_iff.2 ht
    filter_upwards [(hw x t hwx).filter_mono (nhdsWithin_le_nhds), self_mem_nhdsWithin]
      with y hy hyK
    rw [hfin y hyK] at hy
    exact EReal.coe_lt_coe_iff.1 hy
  let q : Plane → ℝ := fun y => ψ y + ‖y‖ ^ 2
  have hq : ContDiff ℝ ∞ q := hψ.add (contDiff_norm_sq ℝ)
  have hF : UpperSemicontinuousOn (fun y => (w y).toReal + -q y) K :=
    hvusc.add hq.continuous.neg.continuousOn.upperSemicontinuousOn
  have h0 : (0 : Plane) ∈ K := Metric.mem_closedBall_self hr.le
  obtain ⟨x, hx, hmax⟩ := hF.exists_isMaxOn ⟨0, h0⟩ (isCompact_closedBall _ _)
  have hmax' : ∀ y ∈ K, (w y).toReal + -q y ≤ (w x).toReal + -q x :=
    fun y hy => isMaxOn_iff.1 hmax y hy
  have hxnorm : ‖x‖ ^ 2 ≤ E := by
    have h0lower := (hv 0 h0).1
    have hxupper := (hv x hx).2
    have hgψ := hmajor x hx
    have hm := hmax' 0 h0
    dsimp [q] at hm
    simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hm
    linarith
  have hxlt : ‖x‖ < r := by nlinarith [norm_nonneg x]
  have hball : closedBall x (r - ‖x‖) ⊆ K := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have := norm_sub_norm_le y x
    show y ∈ Metric.closedBall 0 r
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  let c := (w x).toReal - q x
  refine ⟨x, ?_, c, hxnorm, ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using hxlt
  · exact ⟨univ, univ_mem, (hq.add contDiff_const).contDiffOn⟩
  · refine ⟨r - ‖x‖, by linarith, ?_, ?_⟩
    · intro y hy
      have hyK := hball hy
      rw [hfin y hyK]
      apply EReal.coe_le_coe_iff.2
      have hm := hmax' y hyK
      dsimp [c, q] at hm ⊢
      linarith
    · rw [hfin x hx]
      congr 1
      dsimp [c, q]
      ring

end ParetoPeeling
