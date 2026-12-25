import ParetoPeeling.Steps.Sec3.HammersleyEventIntensity

/-! # Hammersley event configuration law

The event cloud obtained from a planar Poisson strip has the same law as
independently sampled marked events with a Poisson event count.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- A finite encoded event cloud and the sampled marked cloud have the same
configuration law. -/
theorem IsPoissonPointProcess.map_hammersleyEventConfiguration_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate)
    (F : Ω → FinitePointConfiguration Plane) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set Plane) =
      hammersleyEventPoint '' (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L))) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    let Q := (poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
      (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))
    ∃ G : (ℕ × ((ℕ → ℝ) × (ℕ → (Bool × ℝ)))) → FinitePointConfiguration Plane,
      Measurable G ∧ P.map F = Q.map G ∧
      ∀ᵐ q ∂Q, ((G q).points : Set Plane) = PoissonConstruction.points
        (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) := by
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let Q := (poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
    (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))
  let μ := (r : ℝ≥0∞) • ((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint)
  let Y : (ℕ × ((ℕ → ℝ) × (ℕ → (Bool × ℝ)))) → Set Plane := fun q =>
    PoissonConstruction.points (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i))
  have hY : IsPoissonPointProcess Q Y μ :=
    poisson_hammersleyMarkedCloud r τ ((bernoulliMeasure true false p).prod ν) (realIntervalLaw_singleton T)
  have hμfin : μ Set.univ < ∞ := by
    simp [μ, Measure.smul_apply, Measure.map_apply measurable_hammersleyMarkedPoint MeasurableSet.univ]
  obtain ⟨G, hG, hGpts⟩ := hY.exists_measurable_restrictionConfiguration Set.univ MeasurableSet.univ hμfin
  have hGpts' : ∀ᵐ q ∂Q, ((G q).points : Set Plane) = Y q := by
    filter_upwards [hGpts] with q hq
    simpa only [Set.inter_univ] using hq
  let R := planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L)
  have hR : MeasurableSet R := measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
  have hRfin : (volume : Measure Plane) R < ∞ := by
    rw [show R = planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L) from rfl,
      volume_planarCoordinateSet_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hinj : ∀ᵐ ω ∂P, Set.InjOn hammersleyEventPoint (Z ω ∩ R) := by
    filter_upwards [hZ.ae_hammersleyEventPoint_injOn] with ω hω
    exact hω.mono Set.inter_subset_left
  have h_intensity (B : Set Plane) (hB : MeasurableSet B) :
      (volume : Measure Plane) (R ∩ hammersleyEventPoint ⁻¹' B) = μ (Set.univ ∩ B) := by
    have hi := hammersley_uniform_event_intensity_eq T L rate hT hL hrate
    change ((volume : Measure Plane).restrict R).map hammersleyEventPoint = μ at hi
    rw [← hi, Measure.map_apply measurable_hammersleyEventPoint (MeasurableSet.univ.inter hB),
      Measure.restrict_apply (measurable_hammersleyEventPoint (MeasurableSet.univ.inter hB))]
    simp only [Set.inter_univ, Set.inter_comm]
  refine ⟨G, hG, ?_, hGpts'⟩
  exact hZ.map_mappedRestrictionConfiguration_eq hY R Set.univ hR MeasurableSet.univ hRfin hμfin
    hammersleyEventPoint measurable_hammersleyEventPoint hinj h_intensity F hF hFpts G hG hGpts

/-- The bounded source configuration and encoded event cloud have the
product law of independent Poisson particles and sampled marked events. -/
theorem IsPoissonPointProcess.map_source_hammersleyEventConfiguration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate)
    (F : Ω → FinitePointConfiguration ℝ) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) rate ∩ Iic L)
    (E : Ω → FinitePointConfiguration Plane) (hE : Measurable E)
    (hEpts : ∀ᵐ ω ∂P, ((E ω).points : Set Plane) =
      hammersleyEventPoint '' (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L))) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    let Q := (poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
      (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))
    ∃ G : (ℕ × ((ℕ → ℝ) × (ℕ → (Bool × ℝ)))) → FinitePointConfiguration Plane,
      Measurable G ∧
      P.map (fun ω => (F ω, E ω)) =
        (poissonConfigurationLaw ⟨rate * L, mul_nonneg hrate.le hL.le⟩ ν).prod (Q.map G) ∧
      ∀ᵐ q ∂Q, ((G q).points : Set Plane) = PoissonConstruction.points
        (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) := by
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let Q := (poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
    (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))
  obtain ⟨G, hG, hlaw, hGpts⟩ := hZ.map_hammersleyEventConfiguration_eq T L rate hT hL hrate E hE hEpts
  let R := planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L)
  have hR : MeasurableSet R := measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
  have hRfin : (volume : Measure Plane) R < ∞ := by
    rw [show R = planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L) from rfl,
      volume_planarCoordinateSet_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hRpos : ∀ z ∈ R, 0 < z 0 := fun _ hz => hz.1.1
  have hinj : ∀ᵐ ω ∂P, Set.InjOn hammersleyEventPoint (Z ω ∩ R) := by
    filter_upwards [hZ.ae_hammersleyEventPoint_injOn] with ω hω
    exact hω.mono Set.inter_subset_left
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hind := hZ.indepFun_source_mappedFutureConfigurations rate L F hF hFpts R hR hRfin hRpos
    hammersleyEventPoint measurable_hammersleyEventPoint hinj E hE hEpts
  have hmap := hind.map_prod_eq_prod_map_map hF.aemeasurable hE.aemeasurable
  change P.map (fun ω => (F ω, E ω)) = (P.map F).prod (P.map E) at hmap
  refine ⟨G, hG, ?_, hGpts⟩
  rw [hmap, hZ.map_sourceConfiguration_eq rate L hrate.le hL F hF hFpts, hlaw]

end ParetoPeeling
