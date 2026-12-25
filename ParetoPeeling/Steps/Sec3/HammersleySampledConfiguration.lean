import ParetoPeeling.Steps.Sec3.HammersleyChronologicalBridge
import ParetoPeeling.Steps.Sec3.HammersleySamplesRegular

/-! # Sampled and configuration Hammersley evolutions

Almost surely, independently sampled marked events satisfy the conditions
for chronological configuration evolution to agree with sampled evolution.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- A measurable configuration representing the sampled marked cloud gives
exactly the sampled chronological evolution, for every initial state. -/
theorem ae_hammersleyConfigurationChronologicalEvolve_eq_sampled
    (T L : ℝ) (hT : 0 < T) (hL : 0 < L) (p : unitInterval) (r : ℝ≥0)
    (G : (ℕ × ((ℕ → ℝ) × (ℕ → (Bool × ℝ)))) → FinitePointConfiguration Plane)
    (hGpts : let τ := realIntervalLaw T
      let ν := realIntervalLaw L
      letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
      letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
      ∀ᵐ q ∂((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
        (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))),
        ((G q).points : Set Plane) = PoissonConstruction.points
          (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i))) :
    let τ := realIntervalLaw T
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    ∀ᵐ q ∂((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
      (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))),
      ∀ A : FinitePointConfiguration ℝ, hammersleyConfigurationChronologicalEvolve A (G q) =
        hammersleyEventPrefix A (fun i => q.2.2 (chronologicalSampleOrder q.1 q.2.1 i)) q.1 := by
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  filter_upwards [hGpts, ae_hammersleySamples_regular T L hT hL p r] with q hqpts hregular
  have hdistinct : (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) ∈ PoissonConstruction.distinct := by
    intro i j hij he
    apply hij
    apply hregular.1
    have h := congrArg (fun z : Plane => z 0) he
    exact h
  have hmem (z : Plane) : z ∈ (G q).points ↔ ∃ i : Fin q.1,
      hammersleyMarkedPoint (q.2.1 i, q.2.2 i) = z := by
    change z ∈ ((G q).points : Set Plane) ↔ _
    rw [hqpts, PoissonConstruction.points, if_pos hdistinct]
    simp only [Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨⟨i, hi⟩, he⟩
    · rintro ⟨i, he⟩
      exact ⟨i, i.isLt, he⟩
  intro A
  apply hammersleyConfigurationChronologicalEvolve_eq_sampled A (G q) q.1 q.2.1 q.2.2
  · intro i j hij
    exact Fin.ext (hregular.1 hij)
  · intro i _ hbad
    have hx := (hregular.2.2.2 i).1
    linarith
  · exact hmem

end ParetoPeeling
