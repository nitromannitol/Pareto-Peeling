import ParetoPeeling.Steps.Sec3.PoissonSampleCountLaw
import ParetoPeeling.Steps.Sec3.HammersleyMarkedRestriction
import ParetoPeeling.Steps.Sec3.PoissonPlanarStripCounts

/-! # Independent counts of a Poisson configuration

A finite Poisson configuration has independent counts on pairwise disjoint
measurable sets.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- A finite Poisson configuration has independent counts on disjoint sets. -/
theorem poissonConfigurationLaw_iIndepFun_counts (r : ℝ≥0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0) (k : ℕ) (B : Fin k → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun (i : Fin k) (A : FinitePointConfiguration ℝ) => A.count (B i)) (poissonConfigurationLaw r ν) := by
  classical
  let f : ℝ → Plane := fun x => pt 0 x
  have hf : Measurable f := measurable_planarPoint.comp (measurable_const.prodMk measurable_id)
  have hfinj : Function.Injective f := by
    intro x y h
    have h' := congrArg (fun z : Plane => z 1) h
    simpa [f] using h'
  let η := ν.map f
  haveI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hηna : ∀ z, η {z} = 0 := by
    intro z
    change ν.map f {z} = 0
    rw [Measure.map_apply hf (measurableSet_singleton z)]
    by_cases hz : ∃ x, f x = z
    · obtain ⟨x, rfl⟩ := hz
      have hp : f ⁻¹' {f x} = {x} := by
        ext y
        simp only [mem_preimage, mem_singleton_iff]
        exact hfinj.eq_iff
      rw [hp, hna]
    · have hp : f ⁻¹' {z} = ∅ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hz ⟨x, h⟩
      rw [hp, measure_empty]
  let Q := Measure.infinitePi fun _ : ℕ => ν
  let P := (poissonMeasure r).prod Q
  let F : (ℕ × (ℕ → ℝ)) → PoissonConstruction.Space :=
    fun p => (p.1, fun i => f (p.2 i))
  have hseq : Measurable (fun Y : ℕ → ℝ => fun i => f (Y i)) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  have hF : Measurable F := measurable_fst.prodMk (hseq.comp measurable_snd)
  have hpres : MeasurePreserving F P (PoissonConstruction.law r η) := by
    refine ⟨hF, ?_⟩
    change ((poissonMeasure r).prod Q).map (Prod.map id (fun Y : ℕ → ℝ => fun i => f (Y i))) = _
    rw [← Measure.map_prod_map _ _ measurable_id hseq, Measure.map_id,
      Measure.infinitePi_map_pi (fun _ : ℕ => ν) (fun _ => hf)]
    rfl
  have hZ := (PoissonConstruction.isPoissonPointProcess_points r η hηna).comp_measurePreserving hpres
  let C : Fin k → Set Plane := fun i => planarCoordinateSet univ (B i)
  have hC (i : Fin k) : MeasurableSet (C i) :=
    measurableSet_planarCoordinateSet MeasurableSet.univ (hB i)
  have hCfin (i : Fin k) : ((r : ℝ≥0∞) • η) (C i) < ∞ := by
    simp only [Measure.smul_apply, smul_eq_mul]
    finiteness
  have hCdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact Set.disjoint_left.mp (hdisj hij) hi.2 hj.2
  have hind := hZ.iIndepFun_natCount k C hC hCfin hCdisj
  have hind' : iIndepFun (fun (i : Fin k) (p : ℕ × (ℕ → ℝ)) =>
      (FinitePointConfiguration.sample p).count (B i)) P := by
    apply hind.congr
    intro i
    filter_upwards [ae_pairwise_distinct_sample r ν hna] with p hp
    have hp' : F p ∈ PoissonConstruction.distinct := by
      intro a b hab he
      exact hp hab (hfinj he)
    change (PoissonConstruction.points (F p) ∩ C i).encard.toNat = _
    rw [PoissonConstruction.encard_points_inter, if_pos hp', ENat.toNat_coe,
      FinitePointConfiguration.count_sample, if_pos hp]
    simp only [PoissonConstruction.count, Finset.card_filter, C, F, f, planarCoordinateSet,
      mem_setOf_eq, mem_univ, true_and, pt_one]
  have hm (i : Fin k) : Measurable (fun A : FinitePointConfiguration ℝ => A.count (B i)) :=
    FinitePointConfiguration.measurable_count (hB i)
  have htuple : Measurable (fun A : FinitePointConfiguration ℝ => fun i => A.count (B i)) :=
    measurable_pi_lambda _ hm
  have hsample : Measurable (FinitePointConfiguration.sample : ℕ × (ℕ → ℝ) → FinitePointConfiguration ℝ) :=
    FinitePointConfiguration.measurable_sample
  letI : IsProbabilityMeasure (poissonConfigurationLaw r ν) := poissonConfigurationLaw_isProbabilityMeasure r ν
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).2
  change (P.map FinitePointConfiguration.sample).map (fun A i => A.count (B i)) = _
  rw [Measure.map_map htuple hsample]
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hm i).comp hsample).aemeasurable)).1 hind'
  change P.map (fun p i => (FinitePointConfiguration.sample p).count (B i)) = _ at hmap
  change P.map (fun p i => (FinitePointConfiguration.sample p).count (B i)) = _
  rw [hmap]
  congr 1
  funext i
  exact (Measure.map_map (hm i) hsample).symm

/-- Counts on any finite family of pairwise disjoint measurable sets are
independent under a finite Poisson configuration law. -/
theorem poissonConfigurationLaw_iIndepFun_counts_fintype {ι : Type*} [Fintype ι]
    (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0)
    (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun (i : ι) (A : FinitePointConfiguration ℝ) => A.count (B i)) (poissonConfigurationLaw r ν) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hd : Pairwise (Function.onFun Disjoint (B ∘ e)) := by
    intro i j hij
    exact hdisj (fun he => hij (e.injective he))
  have h := poissonConfigurationLaw_iIndepFun_counts r ν hna (Fintype.card ι) (B ∘ e)
    (fun i => hB (e i)) hd
  apply iIndepFun.of_precomp e.surjective
  simpa only [Function.comp_def] using h

end ParetoPeeling
