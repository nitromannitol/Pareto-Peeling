import ParetoPeeling.Proofs.Sec4.Prop43Conditional

/-! # Local upper tests for finite-cloud localization

An upper test for the upper half-relaxed limit yields a uniform affine upper bound on
a fixed compact ball for all sufficiently large indices.
-/

open Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The local Taylor bound holds eventually and uniformly on one fixed ball. -/
theorem onePair_eventually_affine_upper {u : ℕ → Plane → ℝ} {ψ : Plane → ℝ} {x₀ : Plane}
    (hψ : DifferentiableAt ℝ ψ x₀) (htouch : TouchesFromAboveEReal ψ (upperHalfRelaxedLimit u) x₀)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ r > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z ∈ Metric.closedBall x₀ r,
      u n z < ψ x₀ + ⟪gradient ψ x₀, z - x₀⟫_ℝ + θ * ‖z - x₀‖ + ε := by
  obtain ⟨Rt, hRt, hle, _⟩ := htouch
  obtain ⟨rθ, hrθ, htay⟩ := Prop43Conditional.exists_le_add_inner_add_mul_norm hψ hθ
  let r := min Rt rθ
  have hr : 0 < r := lt_min hRt hrθ
  have hrt : r ≤ Rt := min_le_left _ _
  have hrθ' : r ≤ rθ := min_le_right _ _
  refine ⟨r, hr, ?_⟩
  intro ε hε
  obtain ⟨ρ, hρ, hev⟩ := Prop43Conditional.exists_thickening_eventually_lt (isCompact_closedBall x₀ r)
    (g := fun z => ψ x₀ + ⟪gradient ψ x₀, z - x₀⟫_ℝ + θ * ‖z - x₀‖ + ε)
    (((continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).add
      (continuous_const.mul (continuous_id.sub continuous_const).norm)).add continuous_const)
    (fun z hz => by
      have h1 := hle z (Metric.closedBall_subset_closedBall hrt hz)
      have h2 := htay z (Metric.closedBall_subset_closedBall hrθ' hz)
      refine h1.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
      linarith)
  filter_upwards [hev] with n hn z hz
  exact hn z (Metric.self_subset_thickening hρ _ hz)

end ParetoPeeling
