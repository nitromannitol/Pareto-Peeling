import ParetoPeeling.Steps.Sec3.HammersleyChronologicalMean

/-! # Upper mean bound for sampled Hammersley chains

Stationary particles and independent sinks give an upper bound on the mean
of a unit-intensity planar longest chain.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- Removing an independent coordinate from the second component preserves
the law of a product pair. -/
theorem measurePreserving_prod_snd_of_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (κ : Measure γ) [IsProbabilityMeasure κ] :
    MeasurePreserving (fun q : α × (β × γ) => (q.1, q.2.2))
      (μ.prod (ν.prod κ)) (μ.prod κ) := by
  have hm : Measurable (fun q : α × (β × γ) => (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine ⟨hm, ?_⟩
  change (μ.prod (ν.prod κ)).map (Prod.map id Prod.snd) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- The expected longest chain in the unit-intensity sampled box is at most
`rate * L + T / rate`, for every positive particle rate. -/
theorem integral_hammersleyUniform_sampledChain_le (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    (∫ q : ℕ × ((ℕ → ℝ) × (ℕ → Bool × ℝ)),
      ((longestChain (PoissonConstruction.points
        (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) ∩
          planarCoordinateSet (Ioc 0 T) (Ioc 0 L))).toNat : ℝ)
      ∂((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
        (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν)))) ≤ rate * L + T / rate := by
  dsimp only
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let R : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw R ν
  letI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure R ν
  let Qt := Measure.infinitePi (fun _ : ℕ => τ)
  let Qe := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
  let P0 := (poissonMeasure r).prod (Qt.prod Qe)
  let ρ := (poissonMeasure r).prod Qt
  let P := (ρ.prod μ).prod Qe
  let C : (ℕ × ((ℕ → ℝ) × (ℕ → Bool × ℝ))) → ℝ := fun q =>
    ((longestChain (PoissonConstruction.points
      (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) ∩
        planarCoordinateSet (Ioc 0 T) (Ioc 0 L))).toNat : ℝ)
  let f : (((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ)) →
      ℕ × ((ℕ → ℝ) × (ℕ → Bool × ℝ)) := fun q => (q.1.1.1, (q.1.1.2, q.2))
  let g : (ℕ × ((ℕ → ℝ) × (ℕ → Bool × ℝ))) → ℕ × (ℕ → Bool × ℝ) :=
    fun q => (q.1, q.2.2)
  have hf : MeasurePreserving f P P0 := measurePreserving_prod_forget_middle (poissonMeasure r) Qt μ Qe
  have hg : MeasurePreserving g P0 ((poissonMeasure r).prod Qe) :=
    measurePreserving_prod_snd_of_prod (poissonMeasure r) Qt Qe
  have hfg := hg.comp hf
  have hC : Integrable C P0 := integrable_hammersleyUniform_sampledChain T L rate hT hL hrate
  have hCmap : Integrable C (P.map f) := by rwa [hf.map_eq]
  have hC' : Integrable (fun q => C (f q)) P :=
    (integrable_map_measure hCmap.aestronglyMeasurable hf.measurable.aemeasurable).mp hCmap
  have hSink := integrable_hammersleySampleSinkCount r p ν
  have hSinkMap : Integrable (fun z : ℕ × (ℕ → Bool × ℝ) => (hammersleySampleSinkCount z.1 z.2 : ℝ))
      (P.map (g ∘ f)) := by rwa [hfg.map_eq]
  have hSink' : Integrable (fun q => (hammersleySampleSinkCount q.1.1.1 q.2 : ℝ)) P :=
    (integrable_map_measure hSinkMap.aestronglyMeasurable hfg.measurable.aemeasurable).mp hSinkMap
  have hFinal := poisson_uniform_chronologicalFinal_mean L rate hL hrate ρ
  change Integrable (fun q => ((hammersleyChronologicalFinal q).points.card : ℝ)) P ∧
    (∫ q, ((hammersleyChronologicalFinal q).points.card : ℝ) ∂P) = rate * L at hFinal
  have hbound : ∀ᵐ q ∂P, C (f q) ≤
      ((hammersleyChronologicalFinal q).points.card : ℝ) + (hammersleySampleSinkCount q.1.1.1 q.2 : ℝ) := by
    filter_upwards [ae_hammersleySampledChain_le_sink T L hT hL p r μ] with q hq
    dsimp only [C, f, hammersleyChronologicalFinal]
    exact_mod_cast hq
  have hcomp := integral_mono_ae hC' (hFinal.1.add hSink') hbound
  simp only [Pi.add_apply] at hcomp
  rw [integral_add hFinal.1 hSink'] at hcomp
  have hCeq : (∫ q, C (f q) ∂P) = ∫ q, C q ∂P0 := by
    rw [← integral_map hf.measurable.aemeasurable hCmap.aestronglyMeasurable, hf.map_eq]
  have hSeq : (∫ q, (hammersleySampleSinkCount q.1.1.1 q.2 : ℝ) ∂P) = (r : ℝ) * (1 - (p : ℝ)) := by
    change (∫ q, (fun z : ℕ × (ℕ → Bool × ℝ) => (hammersleySampleSinkCount z.1 z.2 : ℝ))
      ((g ∘ f) q) ∂P) = _
    rw [← integral_map hfg.measurable.aemeasurable hSinkMap.aestronglyMeasurable,
      hfg.map_eq, integral_hammersleySampleSinkCount]
  rw [hCeq, hFinal.2, hSeq] at hcomp
  change (∫ q, C q ∂P0) ≤ rate * L + T / rate
  have heq : (r : ℝ) * (1 - (p : ℝ)) = T / rate := by
    change T * (L + 1 / rate) * (1 - rate * L / (rate * L + 1)) = T / rate
    have hden : rate * L + 1 ≠ 0 := by positivity
    field_simp
    ring
  simpa only [heq] using hcomp

end ParetoPeeling
