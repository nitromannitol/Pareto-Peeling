import ParetoPeeling.Steps.Sec3.HammersleySampledConfiguration
import ParetoPeeling.Steps.Sec3.HammersleyEventLaw

/-! # Stationarity of finite Hammersley event configurations

The bounded Poisson source configuration remains Poisson after evolving
through an independent marked Poisson event configuration.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- Reordering independent count, time, initial-state and event coordinates
preserves their product law. -/
theorem measurePreserving_hammersleySampleReorder
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ρ : Measure β) (τ : Measure γ) (κ : Measure δ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] [IsProbabilityMeasure κ] :
    MeasurePreserving (fun q : (((β × γ) × α) × δ) => (q.1.2, (q.1.1.1, (q.1.1.2, q.2))))
      (((ρ.prod τ).prod μ).prod κ) (μ.prod (ρ.prod (τ.prod κ))) := by
  let σ := ρ.prod τ
  have h1 : MeasurePreserving (Prod.map Prod.swap id)
      ((σ.prod μ).prod κ) ((μ.prod σ).prod κ) :=
    (Measure.measurePreserving_swap : MeasurePreserving Prod.swap (σ.prod μ) (μ.prod σ)).prod
      (MeasurePreserving.id κ)
  have h2 := measurePreserving_prodAssoc μ σ κ
  have h3 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ τ κ)
  exact h3.comp (h2.comp h1)

/-- An independent stationary Poisson configuration stays stationary after
chronological evolution through sampled marked events. -/
theorem poisson_uniform_configurationChronological_sampled_law
    (T L rate : ℝ) (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate)
    (G : (ℕ × ((ℕ → ℝ) × (ℕ → (Bool × ℝ)))) → FinitePointConfiguration Plane)
    (hG : Measurable G)
    (hGpts : let τ := realIntervalLaw T
      let ν := realIntervalLaw L
      letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
      letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
      let p := hammersleyUpdateProbability L rate hL hrate
      let r := hammersleyEventMean T L rate hT hL hrate
      ∀ᵐ q ∂((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
        (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))),
        ((G q).points : Set Plane) = PoissonConstruction.points
          (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i))) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    let μ := poissonConfigurationLaw ⟨rate * L, mul_nonneg hrate.le hL.le⟩ ν
    let Q := (poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
      (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))
    (μ.prod Q).map (fun q => hammersleyConfigurationChronologicalEvolve q.1 (G q.2)) = μ := by
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let μ := poissonConfigurationLaw ⟨rate * L, mul_nonneg hrate.le hL.le⟩ ν
  letI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure _ ν
  let Qt := Measure.infinitePi (fun _ : ℕ => τ)
  let Qe := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
  let Q := (poissonMeasure r).prod (Qt.prod Qe)
  let ρ := (poissonMeasure r).prod Qt
  let P := (ρ.prod μ).prod Qe
  have hpres := measurePreserving_hammersleySampleReorder μ (poissonMeasure r) Qt Qe
  have ha := ae_hammersleyConfigurationChronologicalEvolve_eq_sampled T L hT hL p r G hGpts
  have ha' : ∀ᵐ q ∂(μ.prod Q), ∀ A : FinitePointConfiguration ℝ,
      hammersleyConfigurationChronologicalEvolve A (G q.2) =
        hammersleyEventPrefix A (fun i => q.2.2.2 (chronologicalSampleOrder q.2.1 q.2.2.1 i)) q.2.1 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae ha
  have ha'' := hpres.quasiMeasurePreserving.tendsto_ae ha'
  have hm : Measurable (fun q : FinitePointConfiguration ℝ ×
      (ℕ × ((ℕ → ℝ) × (ℕ → (Bool × ℝ)))) =>
      hammersleyConfigurationChronologicalEvolve q.1 (G q.2)) :=
    measurable_hammersleyConfigurationChronologicalEvolve.comp
      (measurable_fst.prodMk (hG.comp measurable_snd))
  change (μ.prod Q).map (fun q => hammersleyConfigurationChronologicalEvolve q.1 (G q.2)) = μ
  rw [← hpres.map_eq, Measure.map_map hm hpres.measurable]
  calc
    _ = P.map (fun q => hammersleyEventPrefix q.1.2
        (fun i => q.2 (chronologicalSampleOrder q.1.1.1 q.1.1.2 i)) q.1.1.1) := by
      apply Measure.map_congr
      filter_upwards [ha''] with q hq
      exact hq q.1.2
    _ = μ := poisson_uniform_hammersleyEventPrefix_chronological_law L rate hL hrate ρ

/-- In a unit planar Poisson cloud, the bounded source configuration
remains a uniform Poisson configuration after its encoded future events. -/
theorem IsPoissonPointProcess.map_hammersleyConfigurationChronologicalEvolve
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate)
    (F : Ω → FinitePointConfiguration ℝ) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) rate ∩ Iic L)
    (E : Ω → FinitePointConfiguration Plane) (hE : Measurable E)
    (hEpts : ∀ᵐ ω ∂P, ((E ω).points : Set Plane) =
      hammersleyEventPoint '' (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L))) :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    P.map (fun ω => hammersleyConfigurationChronologicalEvolve (F ω) (E ω)) =
      poissonConfigurationLaw ⟨rate * L, mul_nonneg hrate.le hL.le⟩ ν := by
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let μ := poissonConfigurationLaw ⟨rate * L, mul_nonneg hrate.le hL.le⟩ ν
  letI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure _ ν
  let Q := (poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
    (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))
  obtain ⟨G, hG, hjoint, hGpts⟩ :=
    hZ.map_source_hammersleyEventConfiguration T L rate hT hL hrate F hF hFpts E hE hEpts
  have hstat := poisson_uniform_configurationChronological_sampled_law T L rate hT hL hrate G hG hGpts
  have hmap : (μ.prod (Q.map G)).map (fun q => hammersleyConfigurationChronologicalEvolve q.1 q.2) = μ := by
    rw [← Measure.map_id (μ := μ), Measure.map_prod_map μ Q measurable_id hG,
      Measure.map_map measurable_hammersleyConfigurationChronologicalEvolve (measurable_id.prodMap hG)]
    simp only [Measure.map_id, Function.comp_def]
    exact hstat
  change P.map ((fun q => hammersleyConfigurationChronologicalEvolve q.1 q.2) ∘
    (fun ω => (F ω, E ω))) = μ
  rw [← Measure.map_map measurable_hammersleyConfigurationChronologicalEvolve (hF.prodMk hE),
    hjoint, hmap]

end ParetoPeeling
