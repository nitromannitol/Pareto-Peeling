import ParetoPeeling.Steps.Sec3.HammersleyIsolatedShortTime

/-! # Stationary particles and later updates

At a fixed positive time, stationary particles on expanding spatial rays
outnumber all later updates in a sufficiently short time window.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- If a later time window is shorter than the stationary source intensity,
then at its start the stationary particle count eventually exceeds the count
of later planar updates by any fixed amount. -/
theorem IsPoissonPointProcess.ae_stationary_counts_dominate_window
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (t s γ δ : ℝ)
    (ht : 0 < t) (hs : 0 ≤ s) (hsγ : s < γ) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (_hB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
        (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) t γ δ))
        (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) t γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) t γ δ, p.1 = q.1 → p = q),
      (Z ω ∩ planarCoordinateSet (Ioc t (t + s)) (Ioc 0 ((n : ℝ) + 1))).encard.toNat + K <
        (hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
          (hammersleyCoupledPoissonEvents (Z ω) t γ δ) hE hties ((n : ℝ) + 1)).card := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hex (n : ℕ) := hZ.exists_coupledRayCounts t ((n : ℝ) + 1) γ δ ht (by positivity) hγ hγδ
  choose N M hN hM hNlaw hMlaw hord hactual using hex
  have hlimN := poisson_normalized_ae_tendsto P N γ hγ.le hN hNlaw
  have hlimU := hZ.ae_planarStrip_spatial_normalized t (t + s) (by linarith)
  filter_upwards [hlimN, hlimU, ae_all_iff.2 hactual] with ω hNω hUω hactualω
  have hlim : Tendsto (fun n : ℕ =>
      ((N n ω : ℝ) -
        ((Z ω ∩ planarCoordinateSet (Ioc t (t + s)) (Ioc 0 ((n : ℝ) + 1))).encard.toNat : ℝ)) /
          ((n : ℝ) + 1)) atTop (𝓝 (γ - s)) := by
    have h := hNω.sub hUω
    convert h using 1
    · funext n
      ring
    · congr 1
      ring
  intro K
  filter_upwards [eventually_gt_of_normalized_tendsto (sub_pos.mpr hsγ) hlim (K : ℝ)] with n hn
  intro hA hB hE hties
  have hactual := (hactualω n hA hB hE hties).1
  have hfilter := hammersleyCoupledCloudLower_filter (hammersleyPoissonSources (Z ω) γ) hA
    (hammersleyCoupledPoissonEvents (Z ω) t γ δ) hE hties
    (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (show (n : ℝ) + 1 ≤ ((n : ℝ) + 1) + 1 by linarith)
  rw [hfilter] at hactual
  have hn' : (((Z ω ∩ planarCoordinateSet (Ioc t (t + s)) (Ioc 0 ((n : ℝ) + 1))).encard.toNat : ℝ) + K) <
      (N n ω : ℝ) := by linarith
  rw [hactual] at hn'
  exact_mod_cast hn'

end ParetoPeeling
