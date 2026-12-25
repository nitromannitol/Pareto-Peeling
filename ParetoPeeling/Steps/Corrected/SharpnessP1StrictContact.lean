import ParetoPeeling.Steps.Corrected.SharpnessP1ContactSelection

/-! # Preservation of strict Hamiltonian inequality at the selected contact -/

open Set Filter Metric
open scoped ContDiff Topology

namespace ParetoPeeling

/-- For a strict smooth profile test, sufficiently accurate half-relaxed
profile bounds yield a nearby upper contact with strict Hamiltonian inequality. -/
theorem sharpnessP1_strict_upper_contact
    (g ψ : Plane → ℝ) (H : Plane → ℝ) {r : ℝ} (hr : 0 < r)
    (hψ : ContDiff ℝ ∞ ψ) (hH : Continuous H)
    (hmajor : ∀ x ∈ closedBall (0 : Plane) r, g x ≤ ψ x)
    (heq : g 0 = ψ 0) (hstrict : 1 < H (gradient ψ 0)) :
    ∃ ρ E : ℝ, 0 < ρ ∧ ρ < r ∧ 0 < E ∧
      ∀ w : Plane → EReal, UpperSemicontinuous w →
      (∀ x ∈ closedBall (0 : Plane) ρ,
        (g x : EReal) ≤ w x ∧ w x ≤ ((g x + E : ℝ) : EReal)) →
      ∃ x ∈ ball (0 : Plane) ρ, ∃ χ : Plane → ℝ,
        IsSmoothTestFunctionAt χ x ∧ TouchesFromAboveEReal χ w x ∧
        1 < H (gradient χ x) := by
  let q : Plane → ℝ := fun y => ψ y + ‖y‖ ^ 2
  have hq : ContDiff ℝ ∞ q := hψ.add (contDiff_norm_sq ℝ)
  have hqgrad : gradient q 0 = gradient ψ 0 := by
    have hdψ : DifferentiableAt ℝ ψ 0 := (hψ.differentiable (by simp)) 0
    have hdq : DifferentiableAt ℝ (fun y : Plane => ‖y‖ ^ 2) 0 :=
      (((contDiff_norm_sq ℝ) : ContDiff ℝ ∞ (fun y : Plane => ‖y‖ ^ 2)).differentiable (by simp)) 0
    change (InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ (ψ + (fun y : Plane => ‖y‖ ^ 2)) 0) = _
    rw [fderiv_add hdψ hdq, fderiv_norm_sq_apply]
    simp only [map_zero, smul_zero, add_zero]
    rfl
  have hgrad : ContinuousAt (gradient q) 0 := by
    have hf : ContinuousAt (fderiv ℝ q) 0 := hq.contDiffAt.continuousAt_fderiv (by simp)
    show ContinuousAt (fun y => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ q y)) 0
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.continuousAt.comp hf
  have hcont : ContinuousAt (fun y => H (gradient q y)) 0 := hH.continuousAt.comp hgrad
  have hstrict' : 1 < H (gradient q 0) := by rwa [hqgrad]
  obtain ⟨s, hs, hsprop⟩ := Metric.mem_nhds_iff.1 (hcont.eventually (lt_mem_nhds hstrict'))
  let ρ := min (r / 2) (s / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hs)
  have hρr : ρ < r := by dsimp [ρ]; have := min_le_left (r / 2) (s / 2); linarith
  have hρs : ρ < s := by dsimp [ρ]; have := min_le_right (r / 2) (s / 2); linarith
  let E := ρ ^ 2 / 2
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨ρ, E, hρ, hρr, hE, ?_⟩
  intro w hw hbound
  have hmajor' : ∀ x ∈ closedBall (0 : Plane) ρ, g x ≤ ψ x :=
    fun x hx => hmajor x ((Metric.closedBall_subset_closedBall hρr.le) hx)
  obtain ⟨x, hx, c, hxnorm, hsmooth, htouch⟩ := sharpnessP1_select_upper_contact g ψ w hρ
    (show E < ρ ^ 2 by dsimp [E]; nlinarith [sq_pos_of_pos hρ]) hψ hw hmajor' heq hbound
  refine ⟨x, hx, fun y => ψ y + ‖y‖ ^ 2 + c, hsmooth, htouch, ?_⟩
  have hxs : x ∈ ball (0 : Plane) s :=
    Metric.ball_subset_ball hρs.le hx
  have hxstrict := hsprop hxs
  have hgrad' : gradient (fun y => ψ y + ‖y‖ ^ 2 + c) x = gradient q x := by
    simp only [gradient, q, fderiv_add_const]
  rwa [hgrad']

end ParetoPeeling
