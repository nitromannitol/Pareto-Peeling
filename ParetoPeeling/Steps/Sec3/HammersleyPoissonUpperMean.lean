import ParetoPeeling.Steps.Sec3.HammersleySampledUpperMean
import ParetoPeeling.Steps.Sec3.PlanarChainMeanScaling

/-! # Upper mean bound for Poisson chains

The finite-box Hammersley bound transfers to every unit-intensity planar
Poisson process because the chain law is determined by its intensity.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- Every unit-intensity planar Poisson cloud has the finite-box mean bound
`rate * L + T / rate`. -/
theorem poisson_planar_chain_mean_Ioc_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Set Plane)
    (hZ : IsPoissonPointProcess P Z volume) (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate) :
    (∫ ω, ((longestChain (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc 0 L))).toNat : ℝ) ∂P) ≤
      rate * L + T / rate := by
  let τ := realIntervalLaw T
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure τ := realIntervalLaw_isProbabilityMeasure hT
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let p := hammersleyUpdateProbability L rate hL hrate
  let r := hammersleyEventMean T L rate hT hL hrate
  let S := planarCoordinateSet (Ioc 0 T) (Ioc 0 L)
  let P' := (poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => τ).prod
    (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))
  let X : (ℕ × ((ℕ → ℝ) × (ℕ → Bool × ℝ))) → Set Plane := fun q =>
    PoissonConstruction.points (q.1, fun i => hammersleyMarkedPoint (q.2.1 i, q.2.2 i)) ∩ S
  have hS : MeasurableSet S := measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
  have hZ' := sharpnessP1_poisson_restrict hZ hS
  have hX : IsPoissonPointProcess P' X ((volume : Measure Plane).restrict S) :=
    poisson_hammersleyUniform_updateCloud T L rate hT hL hrate
  have hfinite (a b : Plane) : ((volume : Measure Plane).restrict S) (rect a b) < ∞ :=
    (Measure.restrict_le_self _).trans_lt ((isCompact_rect a b).measure_lt_top)
  have hLaw := lemma31LawStep_holds Ω P (fun ω => Z ω ∩ S) _ P' X
    ((volume : Measure Plane).restrict S) hZ' hX hfinite S hS
  have hmean := (hLaw.comp (Measurable.of_discrete : Measurable (fun k : ℕ∞ => (k.toNat : ℝ)))).integral_eq
  have heq : (∫ ω, ((longestChain (Z ω ∩ S)).toNat : ℝ) ∂P) =
      ∫ q, ((longestChain (X q)).toNat : ℝ) ∂P' := by
    simpa only [Function.comp_apply, inter_assoc, inter_self, X] using hmean
  rw [heq]
  exact integral_hammersleyUniform_sampledChain_le T L rate hT hL hrate

end ParetoPeeling
