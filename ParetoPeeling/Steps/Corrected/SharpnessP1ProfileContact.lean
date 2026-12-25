import ParetoPeeling.Steps.Corrected.SharpnessP1StrictContact

/-! # Strict upper contacts for the transported sharpness profile -/

open Set Filter Metric
open scoped ContDiff Topology

namespace ParetoPeeling

/-- A sufficiently accurate upper half-relaxed approximation to the transported
profile has a strict upper test in the coordinate neighborhood. -/
theorem sharpnessP1_transported_profile_contact
    (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ) (hR : 2 < R)
    (hH : Continuous φ.effHamiltonian)
    (hstrict : 1 < φ.effHamiltonian
      (gradient (fun x => sharpnessProfileTest R (M.symm x)) 0)) :
    ∃ ρ E : ℝ, 0 < ρ ∧ 0 < E ∧
      (∀ x ∈ closedBall (0 : Plane) ρ, M.symm x ∈ ball (0 : Plane) (1 / 4 : ℝ)) ∧
      ∀ w : Plane → EReal, UpperSemicontinuous w →
      (∀ x ∈ closedBall (0 : Plane) ρ,
        (sharpnessLocalProfile R (M.symm x) : EReal) ≤ w x ∧
        w x ≤ ((sharpnessLocalProfile R (M.symm x) + E : ℝ) : EReal)) →
      ∃ x ∈ ball (0 : Plane) ρ, ∃ χ : Plane → ℝ,
        IsSmoothTestFunctionAt χ x ∧ TouchesFromAboveEReal χ w x ∧
        1 < φ.effHamiltonian (gradient χ x) := by
  obtain ⟨r, hr, hmajor, heq⟩ := sharpness_profile_test_touches_comp hR M
  let L : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap (M.symm : Plane →ₗ[ℝ] Plane)
  have hn : {x : Plane | L x ∈ ball (0 : Plane) (1 / 4 : ℝ)} ∈ 𝓝 0 := by
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by
      simpa using (L.continuous.continuousAt : ContinuousAt L 0).tendsto
    exact ht (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨s, hs, hsprop⟩ := Metric.mem_nhds_iff.1 hn
  let t := min r s
  have ht : 0 < t := lt_min hr hs
  have hψ : ContDiff ℝ ∞ (fun x => sharpnessProfileTest R (M.symm x)) := by
    have c0 : ContDiff ℝ ∞ fun z : Plane => (M.symm z) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp L.contDiff
    have c1 : ContDiff ℝ ∞ fun z : Plane => (M.symm z) 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp L.contDiff
    exact contDiff_const.add (contDiff_const.mul (c0.neg.add c1))
  obtain ⟨ρ, E, hρ, hρt, hE, hc⟩ := sharpnessP1_strict_upper_contact
    (fun x => sharpnessLocalProfile R (M.symm x))
    (fun x => sharpnessProfileTest R (M.symm x)) φ.effHamiltonian ht hψ hH
    (fun x hx => hmajor x (Metric.closedBall_subset_closedBall (min_le_left r s) hx)) heq.symm hstrict
  refine ⟨ρ, E, hρ, hE, ?_, hc⟩
  intro x hx
  apply hsprop
  apply Metric.mem_ball.mpr
  have hx' := Metric.mem_closedBall.mp hx
  have hts : t ≤ s := min_le_right r s
  linarith

end ParetoPeeling
