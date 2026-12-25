import ParetoPeeling.Steps.Sec3.HammersleyFiniteSourceEventIndependence
import ParetoPeeling.Steps.Sec3.FiniteCountIndependence

/-! # Independence of source and future configurations

A bounded source configuration and a finite restriction of future planar
Poisson points are independent.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace ParetoPeeling

/-- A bounded source configuration is independent of the points in any
finite-intensity positive-time region. -/
theorem IsPoissonPointProcess.indepFun_source_futureConfigurations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ)
    (F : Ω → FinitePointConfiguration ℝ) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) γ ∩ Iic L)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : (volume : Measure Plane) R < ∞)
    (hRpos : ∀ z ∈ R, 0 < z 0) (G : Ω → FinitePointConfiguration Plane) (hG : Measurable G)
    (hGpts : ∀ᵐ ω ∂P, ((G ω).points : Set Plane) = Z ω ∩ R) : IndepFun F G P := by
  classical
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  apply FinitePointConfiguration.indepFun_of_independentCellCounts P F G hF hG
  intro k m B C hB hC
  let e := Fintype.equivFin (Fin k → Bool)
  let f := Fintype.equivFin (Fin m → Bool)
  let B' : Fin (Fintype.card (Fin k → Bool)) → Set ℝ := fun i => finiteCountCell B (e.symm i)
  let C' : Fin (Fintype.card (Fin m → Bool)) → Set Plane := fun j => finiteCountCell C (f.symm j)
  have hB' (i) : MeasurableSet (B' i) := measurableSet_finiteCountCell B hB _
  have hC' (j) : MeasurableSet (C' j) := measurableSet_finiteCountCell C hC _
  have hdB : Pairwise (Function.onFun Disjoint B') := by
    intro i j hij
    exact pairwise_disjoint_finiteCountCell B (fun heq => hij (e.symm.injective heq))
  have hdC : Pairwise (Function.onFun Disjoint C') := by
    intro i j hij
    exact pairwise_disjoint_finiteCountCell C (fun heq => hij (f.symm.injective heq))
  have hind := hZ.iIndepFun_finiteSource_finiteFuture_counts γ L F hFpts R hR hRfin hRpos G hGpts
    _ _ B' C' hB' hdB hC' hdC
  let E := (e.sumCongr f).trans finSumFinEquiv
  have hind' := hind.precomp E.injective
  convert hind' using 1
  funext i
  cases i with
  | inl i =>
    funext ω
    simp [E, B', finSumFinEquiv_apply_left]
  | inr j =>
    funext ω
    simp [E, C', finSumFinEquiv_apply_right]

/-- The bounded source configuration and the number of future Poisson points
have the product of their respective Poisson laws. -/
theorem IsPoissonPointProcess.map_sourceConfiguration_futureCount
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ) (hγ : 0 ≤ γ) (hL : 0 < L)
    (F : Ω → FinitePointConfiguration ℝ) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) γ ∩ Iic L)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : (volume : Measure Plane) R < ∞)
    (hRpos : ∀ z ∈ R, 0 < z 0) (G : Ω → FinitePointConfiguration Plane) (hG : Measurable G)
    (hGpts : ∀ᵐ ω ∂P, ((G ω).points : Set Plane) = Z ω ∩ R) :
    P.map (fun ω => (F ω, (G ω).count Set.univ)) =
      (poissonConfigurationLaw ⟨γ * L, mul_nonneg hγ hL.le⟩ (realIntervalLaw L)).prod
        (poissonMeasure ((volume : Measure Plane) R).toNNReal) := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hcount : HasLaw (fun ω => (G ω).count Set.univ)
      (poissonMeasure ((volume : Measure Plane) R).toNNReal) P := by
    apply (hZ.hasLaw_natCount hR hRfin).congr
    filter_upwards [hGpts] with ω hω
    rw [FinitePointConfiguration.count_eq_encard_inter, hω, Set.inter_univ]
  have hc : Measurable (fun ω => (G ω).count Set.univ) :=
    (FinitePointConfiguration.measurable_count MeasurableSet.univ).comp hG
  have hind := (hZ.indepFun_source_futureConfigurations γ L F hF hFpts R hR hRfin hRpos G hG hGpts).comp
    measurable_id (FinitePointConfiguration.measurable_count MeasurableSet.univ)
  have hm := hind.map_prod_eq_prod_map_map hF.aemeasurable hc.aemeasurable
  change P.map (fun ω => (F ω, (G ω).count Set.univ)) = _ at hm
  rw [hm, hZ.map_sourceConfiguration_eq γ L hγ hL F hF hFpts, hcount.map_eq]


end ParetoPeeling
