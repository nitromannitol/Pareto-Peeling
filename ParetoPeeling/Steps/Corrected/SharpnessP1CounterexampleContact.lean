import ParetoPeeling.Steps.Corrected.SharpnessP1ProfileContact
import ParetoPeeling.Steps.Corrected.SharpnessP1ProfileTransport
import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothDensity

/-! # Strict contact from normalized profile estimates -/

open Set Filter Metric
open scoped Topology

namespace ParetoPeeling

/-- Once the normalized half-relaxed bounds are sufficiently accurate, their
transport yields a strict upper test at a point where the density is locally
constant. -/
theorem sharpnessP1_counterexample_contact
    (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ) (hR : 2 < R)
    (hH : Continuous φ.effHamiltonian)
    (hstrict : 1 < φ.effHamiltonian
      (gradient (fun x => sharpnessProfileTest R (M.symm x)) 0)) :
    ∃ E : ℝ, 0 < E ∧ ∀ (A : ℕ → Set Plane) (ε η D e : ℝ),
      (∀ n, (A n).Finite) → 0 < ε → e ≤ E →
      (∀ y ∈ ball (0 : Plane) (1 / 4 : ℝ),
        (sharpnessLocalProfile R y : EReal) ≤ lowerHalfRelaxedLimit
          (fun n => rescaledHeight (φ.compLinearEquiv M) n (M.symm '' A n)) y ∧
        upperHalfRelaxedLimit
          (fun n => rescaledHeight (φ.compLinearEquiv M) n (M.symm '' A n)) y ≤
          ((sharpnessLocalProfile R y + e : ℝ) : EReal)) →
      ∃ x ∈ M '' ball (0 : Plane) (1 / 4 : ℝ), ∃ ψ : Plane → ℝ,
        (∃ V ∈ 𝓝 x, ∀ y ∈ V,
          sharpnessP1_smoothDensity ε η R D (M.symm y) =
            sharpnessP1_smoothDensity ε η R D (M.symm x)) ∧
        IsSmoothTestFunctionAt ψ x ∧
        TouchesFromAboveEReal ψ (upperHalfRelaxedLimit
          (fun n => rescaledHeight φ n (A n))) x ∧
        sharpnessP1_smoothDensity ε η R D (M.symm x) <
          φ.effHamiltonian (gradient ψ x) := by
  obtain ⟨ρ, E, hρ, hE, hmap, hc⟩ :=
    sharpnessP1_transported_profile_contact φ M R hR hH hstrict
  refine ⟨E, hE, ?_⟩
  intro A ε η D e hfin hε he hbound
  have ht := sharpnessP1_transport_relaxed_bounds φ M A hfin
    (ball (0 : Plane) (1 / 4 : ℝ)) (sharpnessLocalProfile R) e hbound
  let w := upperHalfRelaxedLimit (fun n => rescaledHeight φ n (A n))
  have hw : UpperSemicontinuous w := upperSemicontinuous_upperHalfRelaxedLimit _
  have hb : ∀ x ∈ closedBall (0 : Plane) ρ,
      (sharpnessLocalProfile R (M.symm x) : EReal) ≤ w x ∧
      w x ≤ ((sharpnessLocalProfile R (M.symm x) + E : ℝ) : EReal) := by
    intro x hx
    obtain ⟨hl, hu⟩ := ht x (hmap x hx)
    refine ⟨hl.trans (lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit _ x), ?_⟩
    exact hu.trans (EReal.coe_le_coe_iff.2 (by linarith))
  obtain ⟨x, hx, ψ, hψ, htouch, hineq⟩ := hc w hw hb
  have hxball : x ∈ closedBall (0 : Plane) ρ := ball_subset_closedBall hx
  have hxn := hmap x hxball
  have hximage : x ∈ M '' ball (0 : Plane) (1 / 4 : ℝ) :=
    ⟨M.symm x, hxn, M.apply_symm_apply x⟩
  have hopen : IsOpen (M '' ball (0 : Plane) (1 / 4 : ℝ)) :=
    M.toContinuousLinearEquiv.isOpenMap _ isOpen_ball
  have hone : ∀ y ∈ M '' ball (0 : Plane) (1 / 4 : ℝ),
      sharpnessP1_smoothDensity ε η R D (M.symm y) = 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    apply sharpnessP1_smoothDensity_eq_one_on_ball hε hR
    rw [M.symm_apply_apply]
    exact ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 3) hz
  refine ⟨x, hximage, ψ, ⟨_, hopen.mem_nhds hximage, ?_⟩, hψ, htouch, ?_⟩
  · intro y hy
    rw [hone y hy, hone x hximage]
  · rw [hone x hximage]
    exact hineq

end ParetoPeeling
