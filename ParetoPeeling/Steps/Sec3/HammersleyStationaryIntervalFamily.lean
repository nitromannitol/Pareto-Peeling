import ParetoPeeling.Steps.Sec3.HammersleyPartitionCounts
import ParetoPeeling.Steps.Sec3.HammersleyStationaryCountLaw

/-! # Stationary particle counts in moving intervals

For an interval below a characteristic, stationary counts have a linear
almost-sure limit and eventually contribute to the source-free evolution.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- Stationary interval counts have their Poisson laws and normalized limit,
and their particles eventually lie in the source-free square. -/
theorem IsPoissonPointProcess.exists_stationary_interval_family
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ a b : ℝ) (hγ : 0 < γ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hchar : b < 1 / (γ * γ)) :
    ∃ N : ℕ → Ω → ℕ, (∀ n, Measurable (N n)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (N n ω : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 (γ * (b - a)))) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P,
        ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
          (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1)))
          (ht : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1),
            ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1), p.1 = q.1 → p = q),
        N n ω = ((hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
          (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1)) hE ht ((n : ℝ) + 1)).filter
          (fun y => a * ((n : ℝ) + 1) < y ∧ y ≤ b * ((n : ℝ) + 1))).card) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
          (_hB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) (γ + 1)))
          (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1)))
          (ht : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1),
            ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1), p.1 = q.1 → p = q)
          (hU : HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates (Z ω) ((n : ℝ) + 1)))
          (htU : ∀ p ∈ hammersleyPoissonUpdates (Z ω) ((n : ℝ) + 1),
            ∀ q ∈ hammersleyPoissonUpdates (Z ω) ((n : ℝ) + 1), p.1 = q.1 → p = q),
        (hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
          (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1)) hE ht ((n : ℝ) + 1)).filter
          (fun y => a * ((n : ℝ) + 1) < y ∧ y ≤ b * ((n : ℝ) + 1)) ⊆
        hammersleyCloudTruncated ∅ hammersleyLeftFinite_empty
          (hammersleyPoissonUpdates (Z ω) ((n : ℝ) + 1)) hU htU ((n : ℝ) + 1)) := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hex (n : ℕ) := hZ.exists_coupledLower_stationaryConfiguration ((n : ℝ) + 1) ((n : ℝ) + 1)
    γ (γ + 1) (by positivity) (by positivity) hγ (by linarith)
  choose C hC hClaw hCactual using hex
  let N (n : ℕ) (ω : Ω) := (C n ω).count (Ioc (a * ((n : ℝ) + 1)) (b * ((n : ℝ) + 1)))
  have hm (n : ℕ) : Measurable (N n) :=
    (FinitePointConfiguration.measurable_count measurableSet_Ioc).comp (hC n)
  have hc : 0 ≤ γ * (b - a) := mul_nonneg hγ.le (sub_nonneg.mpr hab)
  have hlaw (n : ℕ) : P.map (N n) =
      poissonMeasure ⟨(γ * (b - a)) * ((n : ℝ) + 1), mul_nonneg hc (by positivity)⟩ := by
    have hT : 0 < (n : ℝ) + 1 := by positivity
    have haT : 0 ≤ a * ((n : ℝ) + 1) := mul_nonneg ha hT.le
    have habT : a * ((n : ℝ) + 1) ≤ b * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab hT.le
    have hbT : b * ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by nlinarith
    have hmap : P.map (N n) =
        (poissonConfigurationLaw ⟨γ * ((n : ℝ) + 1), mul_nonneg hγ.le hT.le⟩
          (realIntervalLaw ((n : ℝ) + 1))).map
            (fun A => A.count (Ioc (a * ((n : ℝ) + 1)) (b * ((n : ℝ) + 1)))) := by
      change P.map ((fun A : FinitePointConfiguration ℝ => A.count
        (Ioc (a * ((n : ℝ) + 1)) (b * ((n : ℝ) + 1)))) ∘ C n) = _
      rw [← Measure.map_map (FinitePointConfiguration.measurable_count measurableSet_Ioc) (hC n), hClaw n]
    rw [hmap, poisson_uniformConfiguration_count_law _ _ _ _ hT hγ.le haT habT hbT]
    congr 1
    apply NNReal.eq
    ring
  refine ⟨N, hm, poisson_normalized_ae_tendsto P N _ hc hm hlaw, ?_, ?_⟩
  · intro n
    filter_upwards [hCactual n] with ω hω
    intro hA hE ht
    have hp := hω hA hE ht
    simp only [N, FinitePointConfiguration.count, mem_Ioc, hp]
  · have hb0 : 0 ≤ b := ha.trans hab
    filter_upwards [hZ.ae_stationary_subset_empty_below_characteristic γ b hγ hb0 hb hchar] with ω hω
    filter_upwards [hω] with n hn
    intro hA hB hE ht hU htU
    have hsub := hn hA hB hE ht hU htU
    intro y hy
    obtain ⟨hyB, _, hyb⟩ := Finset.mem_filter.mp hy
    exact hsub (Finset.mem_filter.mpr ⟨hyB, hyb⟩)

end ParetoPeeling
