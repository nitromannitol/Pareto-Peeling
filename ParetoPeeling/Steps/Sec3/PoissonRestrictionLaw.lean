import ParetoPeeling.Steps.Sec3.PoissonFiniteConfiguration
import ParetoPeeling.Steps.Sec3.FiniteConfigurationCells

/-! # Laws of finite Poisson restrictions

Finite restrictions with the same intensity have the same configuration law.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace ParetoPeeling

/-- Independent measurable random variables remain independent under their
joint configuration law. -/
theorem FinitePointConfiguration.iIndepFun_counts_map
    {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → FinitePointConfiguration α) (hF : Measurable F)
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hind : iIndepFun (fun i ω => (F ω).count (B i)) P) :
    iIndepFun (fun i A => A.count (B i)) (P.map F) := by
  letI : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hm (i : ι) : Measurable (fun A : FinitePointConfiguration α => A.count (B i)) :=
    measurable_count (hB i)
  have ht : Measurable (fun A : FinitePointConfiguration α => fun i => A.count (B i)) :=
    measurable_pi_lambda _ hm
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).2
  rw [Measure.map_map ht hF]
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hm i).comp hF).aemeasurable)).1 hind
  change P.map (fun ω i => (F ω).count (B i)) = _ at hmap ⊢
  rw [hmap]
  congr 1
  funext i
  exact (Measure.map_map (hm i) hF).symm

/-- Finite restrictions of Poisson processes with identical restricted
intensities have identical configuration laws. -/
theorem IsPoissonPointProcess.map_restrictionConfiguration_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {Z : Ω → Set Plane} {Z' : Ω' → Set Plane}
    {μ μ' : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (hZ' : IsPoissonPointProcess P' Z' μ')
    (R R' : Set Plane) (hR : MeasurableSet R) (hR' : MeasurableSet R')
    (hRfin : μ R < ∞) (hRfin' : μ' R' < ∞)
    (hintensity : ∀ B : Set Plane, MeasurableSet B → μ (R ∩ B) = μ' (R' ∩ B))
    (F : Ω → FinitePointConfiguration Plane) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = Z ω ∩ R)
    (F' : Ω' → FinitePointConfiguration Plane) (hF' : Measurable F')
    (hFpts' : ∀ᵐ ω ∂P', ((F' ω).points : Set Plane) = Z' ω ∩ R') :
    P.map F = P'.map F' := by
  classical
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  letI : IsProbabilityMeasure P' := hZ'.isProbabilityMeasure
  letI : IsProbabilityMeasure (P.map F) := Measure.isProbabilityMeasure_map hF.aemeasurable
  letI : IsProbabilityMeasure (P'.map F') := Measure.isProbabilityMeasure_map hF'.aemeasurable
  apply FinitePointConfiguration.measure_ext_of_independentCellCounts (P.map F) (P'.map F')
  · intro k B hB
    exact FinitePointConfiguration.iIndepFun_counts_map P F hF (finiteCountCell B)
      (measurableSet_finiteCountCell B hB)
      (hZ.iIndepFun_restrictionConfiguration_counts_fintype R hR hRfin F hFpts
        (finiteCountCell B) (measurableSet_finiteCountCell B hB) (pairwise_disjoint_finiteCountCell B))
  · intro k B hB
    exact FinitePointConfiguration.iIndepFun_counts_map P' F' hF' (finiteCountCell B)
      (measurableSet_finiteCountCell B hB)
      (hZ'.iIndepFun_restrictionConfiguration_counts_fintype R' hR' hRfin' F' hFpts'
        (finiteCountCell B) (measurableSet_finiteCountCell B hB) (pairwise_disjoint_finiteCountCell B))
  · intro k B hB σ
    have hcell := measurableSet_finiteCountCell B hB σ
    rw [Measure.map_map (FinitePointConfiguration.measurable_count hcell) hF,
      Measure.map_map (FinitePointConfiguration.measurable_count hcell) hF']
    simp only [Function.comp_def]
    rw [(hZ.hasLaw_restrictionConfiguration_count R hR hRfin F hFpts _ hcell).map_eq,
      (hZ'.hasLaw_restrictionConfiguration_count R' hR' hRfin' F' hFpts' _ hcell).map_eq,
      hintensity _ hcell]

end ParetoPeeling
