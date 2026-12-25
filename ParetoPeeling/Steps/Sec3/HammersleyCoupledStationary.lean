import ParetoPeeling.Steps.Sec3.HammersleyCoupledChronology
import ParetoPeeling.Steps.Sec3.HammersleyCoupledHalfLine
import ParetoPeeling.Steps.Sec3.HammersleyPoissonCoupling
import ParetoPeeling.Steps.Sec3.HammersleyStationaryCountLaw

/-! # Stationary marginals of the coupled Hammersley cloud

Both finite-cutoff evolutions of the common cloud have measurable versions
with their corresponding stationary Poisson configuration laws.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The lower finite-cutoff evolution has a measurable stationary version. -/
theorem IsPoissonPointProcess.exists_coupledLower_stationaryConfiguration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T L γ δ : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ D : Ω → FinitePointConfiguration ℝ, Measurable D ∧
      P.map D = poissonConfigurationLaw ⟨γ * L, mul_nonneg hγ.le hL.le⟩ (realIntervalLaw L) ∧
      ∀ᵐ ω ∂P, ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
        (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q),
        (D ω).points = hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
          (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties L := by
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  obtain ⟨F, hF, hFpts⟩ := hZ.exists_measurable_sourceConfiguration γ L
  obtain ⟨C, hC, hCpts⟩ := hZ.exists_hammersleyEventConfiguration T L γ
  let D : Ω → FinitePointConfiguration ℝ := fun ω => hammersleyConfigurationChronologicalEvolve (F ω) (C ω)
  have hD : Measurable D := measurable_hammersleyConfigurationChronologicalEvolve.comp (hF.prodMk hC)
  have hstat : P.map D = poissonConfigurationLaw ⟨γ * L, mul_nonneg hγ.le hL.le⟩ (realIntervalLaw L) :=
    hZ.map_hammersleyConfigurationChronologicalEvolve T L γ hT hL hγ F hF hFpts C hC hCpts
  refine ⟨D, hD, hstat, ?_⟩
  filter_upwards [hFpts, hCpts] with ω hFω hCω
  intro hA hE hties
  have hsource : (F ω).points = (hA L).toFinset := by
    apply Finset.coe_injective
    rw [hFω, Set.Finite.coe_toFinset]
  have hc : (((C ω).points : Finset Plane) : Set Plane) =
      hammersleyEventPoint '' (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-γ⁻¹) L)) := by
    simpa only [one_div] using hCω
  have he := hammersleyConfigurationChronologicalEvolve_eq_coupledLower
    (Z ω) T L γ δ hδ hL.le hE hties (F ω) (C ω) hc
  change (hammersleyConfigurationChronologicalEvolve (F ω) (C ω)).points = _
  rw [he, hsource]
  rfl

/-- The upper finite-cutoff evolution has a measurable stationary version. -/
theorem IsPoissonPointProcess.exists_coupledUpper_stationaryConfiguration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T L γ δ : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∃ D : Ω → FinitePointConfiguration ℝ, Measurable D ∧
      P.map D = poissonConfigurationLaw ⟨δ * L, mul_nonneg (hγ.trans_le hγδ).le hL.le⟩ (realIntervalLaw L) ∧
      ∀ᵐ ω ∂P, ∀ (hB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
        (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
        (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q),
        (D ω).points = hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hB
          (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties L := by
  have hδ : 0 < δ := hγ.trans_le hγδ
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  obtain ⟨F, hF, hFpts⟩ := hZ.exists_measurable_sourceConfiguration δ L
  obtain ⟨C, hC, hCpts⟩ := hZ.exists_hammersleyEventConfiguration T L δ
  let D : Ω → FinitePointConfiguration ℝ := fun ω => hammersleyConfigurationChronologicalEvolve (F ω) (C ω)
  have hD : Measurable D := measurable_hammersleyConfigurationChronologicalEvolve.comp (hF.prodMk hC)
  have hstat : P.map D = poissonConfigurationLaw ⟨δ * L, mul_nonneg hδ.le hL.le⟩ (realIntervalLaw L) :=
    hZ.map_hammersleyConfigurationChronologicalEvolve T L δ hT hL hδ F hF hFpts C hC hCpts
  refine ⟨D, hD, hstat, ?_⟩
  filter_upwards [hFpts, hCpts] with ω hFω hCω
  intro hB hE hties
  have hsource : (F ω).points = (hB L).toFinset := by
    apply Finset.coe_injective
    rw [hFω, Set.Finite.coe_toFinset]
  have hc : (((C ω).points : Finset Plane) : Set Plane) =
      hammersleyEventPoint '' (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-δ⁻¹) L)) := by
    simpa only [one_div] using hCω
  have he := hammersleyConfigurationChronologicalEvolve_eq_coupledUpper
    (Z ω) T L γ δ hγ hγδ hL.le hE hties (F ω) (C ω) hc
  change (hammersleyConfigurationChronologicalEvolve (F ω) (C ω)).points = _
  rw [he, hsource]
  rfl

/-- The count to a nonnegative cutoff in a uniform Poisson configuration
has mean equal to rate times cutoff. -/
theorem poisson_uniformConfiguration_count_Iic_law (L rate x : ℝ)
    (hL : 0 < L) (hrate : 0 ≤ rate) (hx : 0 ≤ x) (hxL : x ≤ L) :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    (poissonConfigurationLaw ⟨rate * L, mul_nonneg hrate hL.le⟩ ν).map
      (fun A => A.count (Iic x)) = poissonMeasure ⟨rate * x, mul_nonneg hrate hx⟩ := by
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  change (poissonConfigurationLaw ⟨rate * L, mul_nonneg hrate hL.le⟩ (realIntervalLaw L)).map
    (fun A => A.count (Iic x)) = poissonMeasure ⟨rate * x, mul_nonneg hrate hx⟩
  rw [poissonConfigurationLaw_count_law _ _ (realIntervalLaw_singleton L) measurableSet_Iic]
  apply congrArg (poissonMeasure : ℝ≥0 → Measure ℕ)
  have hp := hammersley_source_parameter rate L hrate hL (Iic x)
  simp only [Real.toNNReal_of_nonneg hrate, Real.toNNReal_of_nonneg (mul_nonneg hrate hL.le)] at hp
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate hL.le⟩
  let s : ℝ≥0 := ⟨rate * x, mul_nonneg hrate hx⟩
  let t : ℝ≥0 := ⟨rate, hrate⟩
  change r * ((realIntervalLaw L) (Iic x)).toNNReal = s
  change r * ((realIntervalLaw L) (Iic x)).toNNReal =
    t * ((volume : Measure ℝ) (Iic x ∩ Ioc 0 L)).toNNReal at hp
  rw [hp]
  have hset : Iic x ∩ Ioc 0 L = Ioc 0 x := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨hyx, hy0, _⟩
      exact ⟨hy0, hyx⟩
    · rintro ⟨hy0, hyx⟩
      exact ⟨hyx, hy0, hyx.trans hxL⟩
  rw [hset, Real.volume_Ioc]
  apply NNReal.eq
  simp only [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal hx,
    sub_zero]
  rfl

/-- A measurable stationary configuration has Poisson left-ray counts. -/
theorem poisson_stationaryConfiguration_count_Iic_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → FinitePointConfiguration ℝ)
    (hD : Measurable D) (L rate x : ℝ) (hL : 0 < L) (hrate : 0 ≤ rate)
    (hx : 0 ≤ x) (hxL : x ≤ L)
    (hstat : P.map D = poissonConfigurationLaw ⟨rate * L, mul_nonneg hrate hL.le⟩ (realIntervalLaw L)) :
    P.map (fun ω => (D ω).count (Iic x)) = poissonMeasure ⟨rate * x, mul_nonneg hrate hx⟩ := by
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  change P.map ((fun A => A.count (Iic x)) ∘ D) = _
  rw [← Measure.map_map (FinitePointConfiguration.measurable_count measurableSet_Iic) hD, hstat]
  exact poisson_uniformConfiguration_count_Iic_law L rate x hL hrate hx hxL

/-- Both stationary marginals can be realized on the same cloud in nested
order. -/
theorem IsPoissonPointProcess.exists_nested_coupledStationaryConfigurations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T L γ δ : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∃ A B : Ω → FinitePointConfiguration ℝ, Measurable A ∧ Measurable B ∧
      P.map A = poissonConfigurationLaw ⟨γ * L, mul_nonneg hγ.le hL.le⟩ (realIntervalLaw L) ∧
      P.map B = poissonConfigurationLaw ⟨δ * L, mul_nonneg (hγ.trans_le hγδ).le hL.le⟩ (realIntervalLaw L) ∧
      ∀ᵐ ω ∂P, (A ω).points ⊆ (B ω).points := by
  have hδ : 0 < δ := hγ.trans_le hγδ
  obtain ⟨A, hA, hAlaw, hApts⟩ := hZ.exists_coupledLower_stationaryConfiguration T L γ δ hT hL hγ hδ
  obtain ⟨B, hB, hBlaw, hBpts⟩ := hZ.exists_coupledUpper_stationaryConfiguration T L γ δ hT hL hγ hγδ
  refine ⟨A, B, hA, hB, hAlaw, hBlaw, ?_⟩
  filter_upwards [hApts, hBpts, poisson_hammersleyCoupling_exists P Z hZ T γ δ hγδ hδ] with ω hAω hBω hc
  obtain ⟨hsrcA, hsrcB, hevents, hties, _⟩ := hc
  rw [hAω hsrcA hevents hties, hBω hsrcB hevents hties]
  exact hammersleyCoupledCloud_mono _ _ hsrcA hsrcB
    (hammersleyPoissonSources_mono (Z ω) hγδ) _ hevents hties L

end ParetoPeeling
