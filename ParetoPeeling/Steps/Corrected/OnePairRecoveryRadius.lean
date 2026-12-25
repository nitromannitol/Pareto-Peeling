import ParetoPeeling.Steps.Corrected.OnePairLocalization
import ParetoPeeling.Steps.Corrected.OnePairViscosityContact
import ParetoPeeling.Steps.Corrected.OnePairConeSlope

/-! # Localization along a recovering subsequence

The remote-point exclusion is derived from the local upper test on the same finite
cloud as the recovering query, without passing segment quasiconcavity to a limit.
-/

open Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The exclusion radius may be chosen inside any prescribed positive radius. -/
theorem onePair_recovery_localization_within {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : ℕ → Set Plane} (hfin : ∀ n, (A n).Finite) {ψ : Plane → ℝ} {x₀ : Plane}
    (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TouchesFromAboveEReal ψ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (A n)) x₀)
    (hv : 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ)
    (hw : 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {k : ℕ → ℕ} {y : ℕ → Plane} (hk : Tendsto k atTop atTop)
    (hy : Tendsto y atTop (𝓝 x₀))
    (hrec : Tendsto (fun j => rescaledHeight φ (k j) (A (k j)) (y j)) atTop (𝓝 (ψ x₀))) :
    ∃ r > 0, r ≤ R₀ / 4 ∧ ∃ δ > 0, ∀ᶠ j in atTop, ∀ z,
      y j - z ∈ φ.flatCone p → r ≤ ‖z - y j‖ →
        rescaledHeight φ (k j) (A (k j)) z < ψ x₀ - δ := by
  obtain ⟨μ, hμ, hcone⟩ := onePair_positive_cone_slope hp hv hw
  obtain ⟨R, hR, hupper⟩ := onePair_eventually_affine_upper hψ htouch (show 0 < μ / 16 by positivity)
  let r := min (R / 4) (R₀ / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr₀ : r ≤ R₀ / 4 := min_le_right _ _
  have hmr : 0 < μ * r := mul_pos hμ hr
  have h2r : 2 * r ≤ R := by have := min_le_left (R / 4) (R₀ / 4); dsimp [r]; linarith
  have hnear : ∀ᶠ j in atTop, ‖y j - x₀‖ ≤ r := by
    filter_upwards [hy.eventually (Metric.ball_mem_nhds x₀ hr)] with j hj
    exact (by simpa [Metric.mem_ball, dist_eq_norm] using hj : ‖y j - x₀‖ < r).le
  have hc : Continuous (fun z : Plane => ⟪gradient ψ x₀, z - x₀⟫_ℝ) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hg : ∀ᶠ j in atTop, ⟪gradient ψ x₀, y j - x₀⟫_ℝ ≤ μ * r / 8 := by
    have ht : Tendsto (fun j => ⟪gradient ψ x₀, y j - x₀⟫_ℝ) atTop (𝓝 (0 : ℝ)) := by
      have ht' := hc.continuousAt.tendsto.comp hy
      change Tendsto (fun j => ⟪gradient ψ x₀, y j - x₀⟫_ℝ) atTop
        (𝓝 (⟪gradient ψ x₀, x₀ - x₀⟫_ℝ)) at ht'
      simpa only [sub_self, inner_zero_right] using ht'
    filter_upwards [ht.eventually (gt_mem_nhds (show 0 < μ * r / 8 by positivity))] with j hj
    exact hj.le
  have hval : ∀ᶠ j in atTop, ψ x₀ - μ * r / 2 ≤ rescaledHeight φ (k j) (A (k j)) (y j) := by
    have hlt : ψ x₀ - μ * r / 2 < ψ x₀ := by linarith
    filter_upwards [hrec.eventually (lt_mem_nhds hlt)] with j hj
    exact hj.le
  have hu := hk.eventually (hupper (μ * r / 8) (by positivity))
  refine ⟨r, hr, hr₀, μ * r / 2, by positivity, ?_⟩
  filter_upwards [hnear, hg, hval, hu] with j hj hgj hvj huj z hz hfar
  apply onePair_remote_lt_of_contact_bound hp hpair (hfin (k j)) (k j) hr hμ hcone hj hgj hz hfar hvj
  intro z hz'
  have hzR : z ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz'.trans h2r
  exact (huj z hzR).le

end ParetoPeeling
