import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeCutoff
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeBaseline
import ParetoPeeling.Proofs.Thm81.LowerViscosityZeroTaylor
import ParetoPeeling.Steps.Thm81.ActiveConeWitnessNeighborhood
import ParetoPeeling.Steps.Thm81.LowerPeelingLimits

/-! # The one-active-cone lower bound (A1): local data at a contact point

Around a contact point `x0` of a smooth test `ψ` with the lower half-relaxed limit `c`, the sampled
witnesses of the non-active cones, the eventual uniform lower bound of the heights, and the
first-order lower bound of the test are packaged as one statement. -/

open Set Filter Topology Metric
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- Local data at a contact point of a smooth test with the lower half-relaxed limit. -/
theorem oneCone_local_data (active : Fin d × Bool) {U : Set (Space d)} (hU : IsOpen U)
    {X : ℕ → Set (Space d)} {x0 : Space d} (hx0 : x0 ∈ U)
    {ψ : Space d → ℝ} (hψ : IsSmoothTestFunctionAt ψ x0)
    {c : Space d → ℝ}
    (hc : ∀ x, (c x : EReal) = lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n)) x)
    {rt : ℝ} (hrt : 0 < rt) (htouch : ∀ y ∈ closedBall x0 rt, ψ y ≤ c y)
    (hunique : ∀ ks : Fin d × Bool, ks ≠ active →
      ¬ ∀ q ∈ linfCone ks.1 ks.2, ⟪gradient ψ x0, q⟫_ℝ ≤ 0)
    (hocc : ∀ B : Set (Space d), IsOpen B → B.Nonempty → B ⊆ U →
      ∀ᶠ n in atTop, (X n ∩ B).Nonempty) :
    ∃ r0 : ℝ, 0 < r0 ∧ closedBall x0 r0 ⊆ U ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : Set (Space d),
      IsOpen N ∧ x0 ∈ N ∧
      (∀ᶠ n in atTop, ∀ ks : Fin d × Bool, ks ≠ active → ∃ w ∈ X n,
        ψ x0 + ρ < rescaledHeight linfNorm n (X n) w ∧ ∀ z ∈ N, w - z ∈ strictCone ks.1 ks.2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ closedBall x0 r0,
        ψ w - ε < rescaledHeight linfNorm n (X n) w) ∧
      (∀ η : ℝ, 0 < η → ∃ rT : ℝ, 0 < rT ∧ ∀ w : Space d, ‖w - x0‖ < rT →
        ψ x0 + ⟪gradient ψ x0, w - x0⟫_ℝ - η * ‖w - x0‖ ≤ ψ w) := by
  obtain ⟨ψ', hψc, r₁, hr₁, hψ'eq⟩ := oneCone_cutoff hψ
  obtain ⟨rU, hrU, hUball⟩ := Metric.isOpen_iff.1 hU x0 hx0
  obtain ⟨r0, hr0, hr0t, hr0r, hr0U⟩ : ∃ r0 : ℝ, 0 < r0 ∧ r0 ≤ rt ∧ r0 ≤ r₁ / 2 ∧ r0 ≤ rU / 2 :=
    ⟨min (min rt (r₁ / 2)) (rU / 2), lt_min (lt_min hrt (half_pos hr₁)) (half_pos hrU),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hK0U : closedBall x0 r0 ⊆ U := fun y hy => hUball (by
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith)
  have hK0sub : closedBall x0 r0 ⊆ ball x0 r₁ := fun y hy => by
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith
  have hK0t : closedBall x0 r0 ⊆ closedBall x0 rt := closedBall_subset_closedBall hr0t
  have hψ'ball : ∀ y ∈ closedBall x0 r0, ψ' y = ψ y := fun y hy => hψ'eq y (hK0sub hy)
  have hdiff : DifferentiableAt ℝ ψ x0 := thm81IsSmoothTestFunctionAt_differentiableAt hψ
  have hev : ψ' =ᶠ[𝓝 x0] ψ := Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr₁) hψ'eq
  have hψ'diff : DifferentiableAt ℝ ψ' x0 := hdiff.congr_of_eventuallyEq hev
  have hgrad : gradient ψ' x0 = gradient ψ x0 := by
    unfold gradient
    rw [hev.fderiv_eq]
  have hψ'x0 : ψ' x0 = ψ x0 := hψ'eq x0 (mem_ball_self hr₁)
  obtain ⟨ρ, N, hρ, hNo, hxN, hw⟩ := eventually_high_sampled_cone_witnesses active X
    (U := U) (W := ball x0 r0) (K := closedBall x0 r0) isOpen_ball
    (fun y hy => hK0U (ball_subset_closedBall hy)) ball_subset_closedBall
    (isCompact_closedBall x0 r0) (mem_ball_self hr0) hψ'diff hψc
    (v := c) (fun y _ => hc y)
    (fun y hy => by rw [hψ'ball y hy]; exact htouch y (hK0t hy))
    (fun ks hks => by rw [hgrad]; exact hunique ks hks) hocc
  refine ⟨r0, hr0, hK0U, ρ, hρ, N, hNo, hxN, ?_, ?_, ?_⟩
  · filter_upwards [hw] with n hn ks hks
    obtain ⟨w, hwX, hlev, hcone⟩ := hn ks hks
    rw [hψ'x0] at hlev
    exact ⟨w, hwX, hlev, hcone⟩
  · intro ε hε
    have h := eventually_uniform_lower_test (u := fun n => rescaledHeight linfNorm n (X n))
      (v := c) (ψ := ψ') (isCompact_closedBall x0 r0) (fun y _ => hc y) hψc
      (fun y hy => by rw [hψ'ball y hy]; exact htouch y (hK0t hy)) hε
    filter_upwards [h] with n hn w hw
    have hnw := hn w hw
    rw [hψ'ball w hw] at hnw
    exact hnw
  · intro η hη
    obtain ⟨rT, hrT, h⟩ := oneCone_first_order hdiff hη
    exact ⟨rT, hrT, fun w hw => h w (by rw [mem_ball, dist_eq_norm]; exact hw)⟩

end ParetoPeeling.HigherDim
