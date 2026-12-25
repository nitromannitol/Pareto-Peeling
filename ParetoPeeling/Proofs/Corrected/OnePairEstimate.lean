import ParetoPeeling.Steps.Corrected.OnePairChainRecovery
import ParetoPeeling.Steps.Corrected.OnePairPositive

/-! # The one-pair viscosity estimate -/

open Filter Set Topology Metric
open scoped ENNReal Pointwise InnerProductSpace

namespace ParetoPeeling

/-- The simplex chain estimate at a positive-slope upper viscosity test. -/
theorem onePair_one_le {φ : PlanarNorm} {p : Plane} (hp : p ∈ φ.cornerSet)
    (hpair : φ.cornerSet = {p, -p}) {U : Set Plane} {f : Plane → ℝ}
    (hU : IsOpen U) (hf : IsAdmissibleDensity U f) {A : ℕ → Set Plane}
    (hfin : ∀ n, (A n).Finite) {g : Plane → ℝ}
    (hgval : ∀ z : Plane, z 0 • φ.flatW p + z 1 • φ.flatV p ∈ U →
      g z = cross (φ.flatW p) (φ.flatV p) * f (z 0 • φ.flatW p + z 1 • φ.flatV p))
    (hchain : ∀ v' : Plane, 0 < v' 0 → 0 < v' 1 → ∀ x' : Plane,
      limsup (fun n : ℕ => (longestChain ((x' +ᵥ ndsSimplex v') ∩
        qLinearMap (φ.flatW p) (φ.flatV p) '' A n) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        ((⨆ y ∈ x' +ᵥ ndsSimplex v', ENNReal.ofReal (g y)) /
          ENNReal.ofReal (v' 0 * v' 1)) ^ (1 / 2 : ℝ))
    {x₀ : Plane} (hx₀ : x₀ ∈ U) {ψ : Plane → ℝ} (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TouchesFromAboveEReal ψ (upperHalfRelaxedLimit fun n => rescaledHeight φ n (A n)) x₀)
    (hv : 0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ) (hw : 0 < ⟪gradient ψ x₀, φ.flatW p⟫_ℝ)
    {F τ : ℝ} (hF : f x₀ < F) (hτ : 0 < τ) (hτ1 : τ < 1) :
    1 ≤ (1 + τ) * Real.sqrt (cross (φ.flatW p) (φ.flatV p) * F /
      (⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ)) := by
  let w := φ.flatW p
  let v := φ.flatV p
  let ξ := gradient ψ x₀
  have ha : 0 < ⟪ξ, v⟫_ℝ := hv
  have hb : 0 < ⟪ξ, w⟫_ℝ := hw
  have hc : 0 < cross w v := ConeReduction.cross_flatW_flatV_pos hp
  obtain ⟨hw1, hv1, _⟩ := isExtremalPair_flatCone hp
  have hm0 := onePair_positive_contact hp hpair hfin hψ htouch hv hw
  have hcopy := htouch
  obtain ⟨_, _, _, hm⟩ := hcopy
  obtain ⟨k, y, hk, hy, hrec⟩ := onePair_exists_recovery hm.symm
  obtain ⟨rF, hrF, hrFU, hrFf⟩ : ∃ r > 0, Metric.ball x₀ r ⊆ U ∧
      ∀ z ∈ Metric.ball x₀ r, f z < F := by
    have h1 : ∀ᶠ z in 𝓝 x₀, f z < F :=
      Filter.Tendsto.eventually (hf.2.2.continuousAt (hU.mem_nhds hx₀)) (gt_mem_nhds hF)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (h1.and (Filter.eventually_of_mem (hU.mem_nhds hx₀) fun z hz => hz))
    exact ⟨r, hr, fun z hz => (hball z hz).2, fun z hz => (hball z hz).1⟩
  obtain ⟨μ, hμ, hcoercive⟩ := onePair_positive_cone_slope hp hv hw
  have hD : 0 < 4 + μ + 2 * ‖ξ‖ + μ := by have := norm_nonneg ξ; linarith
  let θ := min (μ / 2) (μ * τ / (4 * (4 + μ + 2 * ‖ξ‖ + μ)))
  have hθ : 0 < θ := lt_min (half_pos hμ) (div_pos (mul_pos hμ hτ) (by linarith))
  have hθμ : θ ≤ μ / 2 := min_le_left _ _
  have hθD : θ * (4 + μ + 2 * ‖ξ‖ + μ) ≤ μ * τ / 4 := by
    have h1 : θ ≤ μ * τ / (4 * (4 + μ + 2 * ‖ξ‖ + μ)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hD.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hD.ne'] at h2
    exact h2
  obtain ⟨δ, hδ, hloc⟩ := onePair_recovery_simplex hp hpair hfin hψ htouch hv hw hk hy hrec
    hμ hθ hθμ hτ hτ1 hθD hcoercive
  let E := τ / (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ) + (1 + τ) / ⟪ξ, w⟫_ℝ + (1 + τ) / ⟪ξ, v⟫_ℝ
  have hE : 0 < E := by
    dsimp [E]
    exact add_pos (add_pos (div_pos hτ (add_pos ha hb)) (div_pos (by linarith) hb))
      (div_pos (by linarith) ha)
  let η := min (min (δ / 2) (ψ x₀)) (rF / (2 * E))
  have hη : 0 < η := lt_min (lt_min (half_pos hδ) hm0) (div_pos hrF (mul_pos two_pos hE))
  have hηδ : η < δ := by
    have h := (min_le_left _ _ : η ≤ min (δ / 2) (ψ x₀))
    have h' := (min_le_left (δ / 2) (ψ x₀))
    linarith
  have hηm : η ≤ ψ x₀ := (min_le_left _ _ : η ≤ min (δ / 2) (ψ x₀)).trans (min_le_right _ _)
  have hηE : η * E ≤ rF / 2 := by
    have h1 : η ≤ rF / (2 * E) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hE.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hE.ne'] at h2
    exact h2
  let κ := τ * η / (2 * (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ))
  have hκ : 0 < κ := div_pos (mul_pos hτ hη) (mul_pos two_pos (add_pos ha hb))
  have hκab : κ * (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ) = τ * η / 2 := by
    dsimp [κ]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (add_pos ha hb).ne']
  let h := η * (1 + τ)
  have hh : 0 < h := mul_pos hη (by linarith)
  let S := (qLinearMap w v x₀ + pt κ κ) +ᵥ ndsSimplex (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h))
  have hloc' := hloc η hη hηδ κ hκ (by linarith [hκab])
  have hgS : ∀ z ∈ S, g z ≤ cross w v * F := by
    intro z hz
    have h1 := Prop43Conditional.norm_sub_le_of_mem_simplex hc.ne' hw1 hv1 ha hb hh hκ.le hz
    have h2κ : 2 * κ = τ * η / (⟪ξ, v⟫_ℝ + ⟪ξ, w⟫_ℝ) := by
      rw [eq_div_iff (add_pos ha hb).ne']; linarith [hκab]
    have e : 2 * κ + h / ⟪ξ, w⟫_ℝ + h / ⟪ξ, v⟫_ℝ = η * E := by
      rw [h2κ]; dsimp [h, E]; ring
    have hmem : z 0 • w + z 1 • v ∈ Metric.ball x₀ rF := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    rw [hgval z (hrFU hmem)]
    exact mul_le_mul_of_nonneg_left (hrFf _ hmem).le hc.le
  have hF0 : 0 < F := (hf.2.1 x₀ hx₀).trans hF
  let s := Real.sqrt (cross w v * F / (⟪ξ, v⟫_ℝ * ⟪ξ, w⟫_ℝ))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hv'0 : 0 < (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h)) 0 := by rw [pt_zero]; exact div_pos hb hh
  have hv'1 : 0 < (pt (⟪ξ, w⟫_ℝ / h) (⟪ξ, v⟫_ℝ / h)) 1 := by rw [pt_one]; exact div_pos ha hh
  have hbound := (hchain _ hv'0 hv'1 (qLinearMap w v x₀ + pt κ κ)).trans
    (by simpa only [pt_zero, pt_one] using (Prop43Conditional.simplex_bound_le
      (S := S) (mul_pos hc hF0).le ha hb hh hgS))
  have hcut := onePair_recovery_cutoff_le_chain hp hfin hk hηm (mul_nonneg hs hh.le) hrec hloc' hbound
  have : η * 1 ≤ η * ((1 + τ) * s) := by dsimp [h] at hcut; nlinarith
  exact le_of_mul_le_mul_left this hη

end ParetoPeeling
