import ParetoPeeling.Steps.Sec3.PoissonSampleCountLaw
import ParetoPeeling.Steps.Sec3.HammersleyChronologicalMean

/-! # Stationary Hammersley particle counts

A stationary Hammersley configuration has a Poisson number of particles in
any subinterval, with mean equal to the interval length times the intensity.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
namespace ParetoPeeling

/-- A uniform Poisson configuration has Poisson count in every subinterval. -/
theorem poisson_uniformConfiguration_count_law (L rate a b : ℝ)
    (hL : 0 < L) (hrate : 0 ≤ rate) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate hL.le⟩
    (poissonConfigurationLaw r ν).map (fun A => A.count (Ioc a b)) =
      poissonMeasure ⟨rate * (b - a), mul_nonneg hrate (sub_nonneg.mpr hab)⟩ := by
  dsimp only
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate hL.le⟩
  change (poissonConfigurationLaw r ν).map (fun A => A.count (Ioc a b)) = _
  rw [poissonConfigurationLaw_count_law r ν (realIntervalLaw_singleton L) measurableSet_Ioc]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]
  change rate * L * (ν.real (Ioc a b)) = rate * (b - a)
  rw [realIntervalLaw_real_Ioc hL ha hab hb]
  field_simp

/-- Chronological Hammersley evolution preserves the Poisson subinterval
count law of an independent stationary initial configuration. -/
theorem poisson_uniform_chronologicalFinal_count_law (L rate a b : ℝ)
    (hL : 0 < L) (hrate : 0 < rate) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (ρ : Measure (ℕ × (ℕ → ℝ))) [IsProbabilityMeasure ρ] :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    let Q := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
    ((ρ.prod μ).prod Q).map (fun q => (hammersleyChronologicalFinal q).count (Ioc a b)) =
      poissonMeasure ⟨rate * (b - a), mul_nonneg hrate.le (sub_nonneg.mpr hab)⟩ := by
  dsimp only
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  let p := hammersleyUpdateProbability L rate hL hrate
  let Q := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
  let P := (ρ.prod μ).prod Q
  change P.map ((fun A => A.count (Ioc a b)) ∘ hammersleyChronologicalFinal) = _
  rw [← Measure.map_map (FinitePointConfiguration.measurable_count measurableSet_Ioc)
    measurable_hammersleyChronologicalFinal]
  have hstat : P.map hammersleyChronologicalFinal = μ :=
    poisson_uniform_hammersleyEventPrefix_chronological_law L rate hL hrate ρ
  rw [hstat]
  exact poisson_uniformConfiguration_count_law L rate a b hL hrate.le ha hab hb

end ParetoPeeling
