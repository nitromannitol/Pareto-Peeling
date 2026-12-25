import ParetoPeeling.Steps.Sec3.HammersleyCoupledStationary
import ParetoPeeling.Steps.Sec3.FiniteConfigurationOrder

/-! # Measurable nested Hammersley configurations

The stationary coupled finite-cutoff configurations can be chosen
measurably and nested at every outcome.
-/

open Set MeasureTheory ProbabilityTheory Filter
namespace ParetoPeeling

/-- Both coupled stationary finite configurations have measurable versions
that are nested everywhere and agree almost surely with the cloud evolutions. -/
theorem IsPoissonPointProcess.exists_globallyNested_coupledStationaryConfigurations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T L γ δ : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∃ A B : Ω → FinitePointConfiguration ℝ, Measurable A ∧ Measurable B ∧
      P.map A = poissonConfigurationLaw ⟨γ * L, mul_nonneg hγ.le hL.le⟩ (realIntervalLaw L) ∧
      P.map B = poissonConfigurationLaw ⟨δ * L, mul_nonneg (hγ.trans_le hγδ).le hL.le⟩ (realIntervalLaw L) ∧
      (∀ ω, (A ω).points ⊆ (B ω).points) ∧
      ∀ᵐ ω ∂P, ∀ (hsrcA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (hsrcB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
        (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
        (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q),
        (A ω).points = hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
            (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties L ∧
        (B ω).points = hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
            (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties L := by
  have hδ : 0 < δ := hγ.trans_le hγδ
  obtain ⟨A, hA, hAlaw, hApts⟩ := hZ.exists_coupledLower_stationaryConfiguration T L γ δ hT hL hγ hδ
  obtain ⟨B, hB, hBlaw, hBpts⟩ := hZ.exists_coupledUpper_stationaryConfiguration T L γ δ hT hL hγ hγδ
  have hab : ∀ᵐ ω ∂P, (A ω).points ⊆ (B ω).points := by
    filter_upwards [hApts, hBpts, poisson_hammersleyCoupling_exists P Z hZ T γ δ hγδ hδ] with ω ha hb hc
    obtain ⟨hsrcA, hsrcB, hE, hties, _⟩ := hc
    rw [ha hsrcA hE hties, hb hsrcB hE hties]
    exact hammersleyCoupledCloud_mono _ _ hsrcA hsrcB
      (hammersleyPoissonSources_mono (Z ω) hγδ) _ hE hties L
  obtain ⟨A', hA', hae, hnested⟩ :=
    FinitePointConfiguration.exists_measurable_nested_modification P A B hA hB hab
  have hA'law : P.map A' = poissonConfigurationLaw ⟨γ * L, mul_nonneg hγ.le hL.le⟩ (realIntervalLaw L) := by
    rw [Measure.map_congr hae, hAlaw]
  refine ⟨A', B, hA', hB, hA'law, hBlaw, hnested, ?_⟩
  filter_upwards [hae, hApts, hBpts] with ω heq ha hb
  intro hsrcA hsrcB hE hties
  rw [heq]
  exact ⟨ha hsrcA hE hties, hb hsrcB hE hties⟩

end ParetoPeeling
