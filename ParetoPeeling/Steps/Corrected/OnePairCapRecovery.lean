import ParetoPeeling.Steps.Corrected.OnePairRecoveryRadius
import ParetoPeeling.Steps.Corrected.OnePairCap

/-! # Localization of high points to a simplex along recovery -/

open Filter Set Topology Metric
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- Along a recovering sequence, sufficiently high backward-cone points belong to
one fixed enlarged simplex, for every sufficiently small height threshold. -/
theorem onePair_recovery_simplex {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    {A : ℕ → Set Plane} (hfin : ∀ n, (A n).Finite) {ψ : Plane → ℝ} {x₀ : Plane}
    (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TouchesFromAboveEReal ψ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (A n)) x₀)
    (hv : 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ)
    (hw : 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ)
    {k : ℕ → ℕ} {y : ℕ → Plane} (hk : Tendsto k atTop atTop)
    (hy : Tendsto y atTop (𝓝 x₀))
    (hrec : Tendsto (fun j => rescaledHeight φ (k j) (A (k j)) (y j)) atTop (𝓝 (ψ x₀)))
    {μ θ τ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hθμ : θ ≤ μ / 2)
    (hτ : 0 < τ) (hτ1 : τ < 1)
    (hθD : θ * (4 + μ + 2 * ‖gradient ψ x₀‖ + μ) ≤ μ * τ / 4)
    (hcoercive : ∀ q ∈ φ.flatCone p, μ * ‖q‖ ≤ ⟪gradient ψ x₀, q⟫_ℝ) :
    ∃ δ > 0, ∀ η, 0 < η → η < δ → ∀ κ, 0 < κ →
      κ * (⟪gradient ψ x₀, φ.flatV p⟫_ℝ + ⟪gradient ψ x₀, φ.flatW p⟫_ℝ) ≤ η * τ / 2 →
      ∀ᶠ j in atTop, ∀ z, y j - z ∈ φ.flatCone p →
        ψ x₀ - η ≤ rescaledHeight φ (k j) (A (k j)) z →
        qLinearMap (φ.flatW p) (φ.flatV p) z ∈
          (qLinearMap (φ.flatW p) (φ.flatV p) x₀ + pt κ κ) +ᵥ
            ndsSimplex (pt (⟪gradient ψ x₀, φ.flatW p⟫_ℝ / (η * (1 + τ)))
              (⟪gradient ψ x₀, φ.flatV p⟫_ℝ / (η * (1 + τ)))) := by
  obtain ⟨R, hR, hupper⟩ := onePair_eventually_affine_upper hψ htouch hθ
  obtain ⟨r, hr, hrR, δ, hδ, hremote⟩ :=
    onePair_recovery_localization_within hp hpair hfin hψ htouch hv hw hR hk hy hrec
  refine ⟨δ, hδ, ?_⟩
  intro η hη hηδ κ hκ hκbound
  have hnear : ∀ᶠ j in atTop, ‖y j - x₀‖ ≤ min η r := by
    filter_upwards [hy.eventually (Metric.ball_mem_nhds x₀ (lt_min hη hr))] with j hj
    exact (by simpa [Metric.mem_ball, dist_eq_norm] using hj : ‖y j - x₀‖ < min η r).le
  have hcoords : ∀ᶠ j in atTop,
      (qLinearMap (φ.flatW p) (φ.flatV p) (y j - x₀)) 0 ≤ κ ∧
      (qLinearMap (φ.flatW p) (φ.flatV p) (y j - x₀)) 1 ≤ κ := by
    have hc : Continuous (fun z => qLinearMap (φ.flatW p) (φ.flatV p) (z - x₀)) :=
      (continuous_qLinearMap (ConeReduction.cross_flatW_flatV_pos hp).ne').comp
        (continuous_id.sub continuous_const)
    have hzero : qLinearMap (φ.flatW p) (φ.flatV p) (x₀ - x₀) = 0 := by
      rw [sub_self, ← coe_qLinearEquiv_symm (ConeReduction.cross_flatW_flatV_pos hp).ne']
      exact map_zero _
    have ht := (hc.tendsto' x₀ 0 hzero).comp hy
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hκ)] with j hj
    change dist (qLinearMap (φ.flatW p) (φ.flatV p) (y j - x₀)) 0 < κ at hj
    rw [dist_zero_right] at hj
    exact ⟨(le_abs_self _).trans ((abs_apply_le_norm _ 0).trans hj.le),
      (le_abs_self _).trans ((abs_apply_le_norm _ 1).trans hj.le)⟩
  have hη'η : τ * η / 4 ≤ η := by nlinarith
  have hh : 0 < η * (1 + τ) := by positivity
  have hu := hk.eventually (hupper (τ * η / 4) (by positivity))
  filter_upwards [hremote, hnear, hcoords, hu] with j hj hn hc huj z hz hval
  have hznear : ‖z - y j‖ < r := by
    by_contra h
    have ht := hj z hz (le_of_not_gt h)
    linarith
  have hzR : z ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have ht := norm_sub_le_norm_sub_add_norm_sub z (y j) x₀
    have hn' := hn.trans (min_le_right η r)
    linarith
  exact onePair_mem_simplex_of_contact_bound hp hμ hθ.le hθμ hθD hcoercive hz
    (hn.trans (min_le_left η r)) hval (huj z hzR) hη'η hh hc.1 hc.2 hκbound

end ParetoPeeling
