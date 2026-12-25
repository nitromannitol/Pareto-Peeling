import ParetoPeeling.Steps.Sec3.PoissonConfigurationIndependentCounts
import ParetoPeeling.Steps.Sec3.FiniteConfigurationCells

/-! # Uniqueness of finite Poisson configuration laws

A finite configuration with the Poisson count laws and independence on
disjoint measurable sets has the finite Poisson sample law.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace ParetoPeeling

/-- Independent Poisson counts on measurable sets determine the finite
Poisson configuration law. -/
theorem poissonConfigurationLaw_unique
    (μ : Measure (FinitePointConfiguration ℝ)) [IsProbabilityMeasure μ]
    (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0)
    (hind : ∀ (ι : Type) [Fintype ι] (B : ι → Set ℝ),
      (∀ i, MeasurableSet (B i)) → Pairwise (Function.onFun Disjoint B) →
      iIndepFun (fun i A => A.count (B i)) μ)
    (hlaw : ∀ B : Set ℝ, MeasurableSet B →
      μ.map (fun A => A.count B) = poissonMeasure (r * (ν B).toNNReal)) :
    μ = poissonConfigurationLaw r ν := by
  classical
  letI : IsProbabilityMeasure (poissonConfigurationLaw r ν) := poissonConfigurationLaw_isProbabilityMeasure r ν
  apply FinitePointConfiguration.measure_ext_of_independentCellCounts μ (poissonConfigurationLaw r ν)
  · intro k B hB
    exact hind (Fin k → Bool) (finiteCountCell B) (measurableSet_finiteCountCell B hB)
      (pairwise_disjoint_finiteCountCell B)
  · intro k B hB
    exact poissonConfigurationLaw_iIndepFun_counts_fintype r ν hna (finiteCountCell B)
      (measurableSet_finiteCountCell B hB) (pairwise_disjoint_finiteCountCell B)
  · intro k B hB σ
    rw [hlaw _ (measurableSet_finiteCountCell B hB σ),
      poissonConfigurationLaw_count_law r ν hna (measurableSet_finiteCountCell B hB σ)]

end ParetoPeeling
