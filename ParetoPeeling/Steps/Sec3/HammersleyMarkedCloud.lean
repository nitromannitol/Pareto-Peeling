import ParetoPeeling.Steps.Sec3.MarkedPoissonSamples
import ParetoPeeling.Steps.Sec3.HammersleyChronologicalStationarity

/-! # Marked space-time clouds

Update events are represented by their time and location, while sink events
are placed on a distinct spatial line. A diffuse time law ensures that the
resulting planar law has no atoms.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- Encode update events at their location and sink events on the line `x = -1`. -/
noncomputable def hammersleyMarkedPoint (p : ℝ × (Bool × ℝ)) : Plane :=
  pt p.1 (if p.2.1 then p.2.2 else -1)

/-- The marked point map is measurable. -/
theorem measurable_hammersleyMarkedPoint : Measurable hammersleyMarkedPoint := by
  have hloc : Measurable (fun p : ℝ × (Bool × ℝ) => if p.2.1 then p.2.2 else -1) := by
    apply Measurable.ite
    · exact measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
    · exact measurable_snd.comp measurable_snd
    · exact measurable_const
  have hcoords : Measurable (fun p : ℝ × (Bool × ℝ) =>
      (![p.1, if p.2.1 then p.2.2 else -1] : Fin 2 → ℝ)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_fst
    · exact hloc
  exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp hcoords

/-- The marked planar law is nonatomic when the time law is nonatomic. -/
theorem hammersleyMarkedPoint_singleton (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (ν : Measure (Bool × ℝ)) [IsProbabilityMeasure ν]
    (hna : ∀ t, τ {t} = 0) (z : Plane) : (τ.prod ν).map hammersleyMarkedPoint {z} = 0 := by
  rw [Measure.map_apply measurable_hammersleyMarkedPoint (measurableSet_singleton z)]
  apply measure_mono_null (show hammersleyMarkedPoint ⁻¹' {z} ⊆ {z 0} ×ˢ Set.univ from ?_) ?_
  · intro p hp
    have hp' : hammersleyMarkedPoint p = z := hp
    exact ⟨by simpa only [Set.mem_singleton_iff, hammersleyMarkedPoint, pt_zero] using
      congrArg (fun x : Plane => x 0) hp', Set.mem_univ _⟩
  · rw [Measure.prod_prod, hna, zero_mul]

/-- Independent time and event sequences with a Poisson count produce a
marked planar Poisson point process. -/
theorem poisson_hammersleyMarkedCloud (r : ℝ≥0) (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (ν : Measure (Bool × ℝ)) [IsProbabilityMeasure ν] (hna : ∀ t, τ {t} = 0) :
    IsPoissonPointProcess
      ((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
        (Measure.infinitePi fun _ : ℕ => ν)))
      (fun p => PoissonConstruction.points
        (p.1, fun i => hammersleyMarkedPoint (p.2.1 i, p.2.2 i)))
      ((r : ℝ≥0∞) • ((τ.prod ν).map hammersleyMarkedPoint)) :=
  poisson_markedSamples_isPoissonPointProcess r τ ν hammersleyMarkedPoint
    measurable_hammersleyMarkedPoint (hammersleyMarkedPoint_singleton τ ν hna)

end ParetoPeeling
