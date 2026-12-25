import ParetoPeeling.Steps.Sec3.PoissonSampleCountLaw
import ParetoPeeling.Steps.Sec3.HammersleyChronologicalSinkCount
import ParetoPeeling.Steps.Sec3.HammersleyUniformMarkedIntensity

/-! # Law of the number of Hammersley sinks

Thinning the Poisson event count by the sink flag yields a Poisson sink count.
Chronological sorting leaves this count unchanged.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
namespace ParetoPeeling

/-- A Poisson number of independently marked events has a Poisson number of
sinks, with the mean thinned by the sink probability. -/
theorem hammersleySampleSinkCount_law (r : ℝ≥0) (p : unitInterval)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ =>
      (bernoulliMeasure true false p).prod ν)).map
      (fun q => hammersleySampleSinkCount q.1 q.2) =
    poissonMeasure (r * unitInterval.toNNReal (unitInterval.symm p)) := by
  classical
  let M := (bernoulliMeasure true false p).prod ν
  let B : Set (Bool × ℝ) := {false} ×ˢ univ
  have hB : MeasurableSet B := (measurableSet_singleton false).prod MeasurableSet.univ
  have hcount : (fun q : ℕ × (ℕ → Bool × ℝ) => hammersleySampleSinkCount q.1 q.2) =
      (fun q => ∑ i ∈ Finset.range q.1, if q.2 i ∈ B then 1 else 0) := by
    funext q
    simp only [hammersleySampleSinkCount]
    apply Finset.sum_congr rfl
    intro i hi
    cases h : (q.2 i).1 <;> simp [B, h]
  rw [hcount]
  change ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => M)).map _ = _
  have hlaw : ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => M)).map
      (fun q => ∑ i ∈ Finset.range q.1, if q.2 i ∈ B then 1 else 0) =
      poissonMeasure (r * (M B).toNNReal) := by
    convert poisson_sample_count_law r M hB using 1
    congr 1
    funext q
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hx : q.2 i ∈ B <;> simp [hx]
  rw [hlaw]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]
  change (r : ℝ) * M.real B = (r : ℝ) * (1 - (p : ℝ))
  congr 1
  change ((bernoulliMeasure true false p).prod ν).real ({false} ×ˢ univ) = _
  rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  change (bernoulliMeasure true false p).real {false} = _
  exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp)

/-- Under the uniform Hammersley event construction, the sink count in a
time interval of length `T` has mean `T / rate`. -/
theorem hammersleyUniform_sinkCount_law (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate) :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let p := hammersleyUpdateProbability L rate hL hrate
    let r := hammersleyEventMean T L rate hT hL hrate
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ =>
      (bernoulliMeasure true false p).prod ν)).map
      (fun q => hammersleySampleSinkCount q.1 q.2) =
    poissonMeasure ⟨T / rate, div_nonneg hT.le hrate.le⟩ := by
  dsimp only
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  change ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ =>
    (bernoulliMeasure true false p).prod ν)).map _ = _
  rw [hammersleySampleSinkCount_law r p ν]
  congr 1
  apply NNReal.eq
  change T * (L + 1 / rate) * (1 - rate * L / (rate * L + 1)) = T / rate
  have hden : rate * L + 1 ≠ 0 := by positivity
  field_simp
  ring

end ParetoPeeling
