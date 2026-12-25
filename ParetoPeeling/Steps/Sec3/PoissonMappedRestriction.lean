import ParetoPeeling.Steps.Sec3.PoissonRestrictionLaw

/-! # Images of finite Poisson restrictions

A measurable image of a bounded Poisson restriction has a measurable
configuration version when the map is almost surely injective on the points.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace ParetoPeeling

/-- On an injective restriction, the count of an image is the count of the
corresponding preimage. -/
theorem encard_image_inter_of_injOn {α β : Type*} (f : α → β) (A : Set α)
    (hf : Set.InjOn f A) (B : Set β) :
    (f '' A ∩ B).encard = (A ∩ f ⁻¹' B).encard := by
  rw [← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).encard_image]

/-- An almost surely injective image of a finite Poisson restriction has a
measurable finite-configuration version. -/
theorem IsPoissonPointProcess.exists_measurable_mappedRestrictionConfiguration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    {μ : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : μ R < ∞)
    (f : Plane → Plane) (hf : Measurable f)
    (hinj : ∀ᵐ ω ∂P, Set.InjOn f (Z ω ∩ R)) :
    ∃ F : Ω → FinitePointConfiguration Plane, Measurable F ∧
      ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = f '' (Z ω ∩ R) := by
  let X : Ω → Set Plane := fun ω => f '' (Z ω ∩ R)
  let N : Set Plane → Ω → ℕ∞ := fun B ω => (Z ω ∩ (R ∩ f ⁻¹' B)).encard
  have hN (B : Set Plane) (hB : MeasurableSet B) : Measurable (N B) :=
    hZ.measurable_encard_inter (R ∩ f ⁻¹' B) (hR.inter (hf hB))
      ((measure_mono Set.inter_subset_left).trans_lt hRfin)
  have hgood : ∀ᵐ ω ∂P, (X ω).Finite ∧ ∀ B, MeasurableSet B → (X ω ∩ B).encard = N B ω := by
    filter_upwards [hZ.ae_finite_inter hR hRfin, hinj] with ω hfinite hω
    refine ⟨hfinite.image f, ?_⟩
    intro B hB
    change (f '' (Z ω ∩ R) ∩ B).encard = (Z ω ∩ (R ∩ f ⁻¹' B)).encard
    rw [encard_image_inter_of_injOn f _ hω, Set.inter_assoc]
  exact exists_measurable_finiteConfiguration_of_count_representation P X N hN hgood

/-- Counts of disjoint sets in an almost surely injective image of a finite
Poisson restriction are independent. -/
theorem IsPoissonPointProcess.iIndepFun_mappedRestrictionConfiguration_counts
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {Z : Ω → Set Plane}
    {μ : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : μ R < ∞)
    (f : Plane → Plane) (hf : Measurable f)
    (hinj : ∀ᵐ ω ∂P, Set.InjOn f (Z ω ∩ R))
    (F : Ω → FinitePointConfiguration Plane)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = f '' (Z ω ∩ R))
    (B : ι → Set Plane) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => (F ω).count (B i)) P := by
  let C : ι → Set Plane := fun i => R ∩ f ⁻¹' B i
  have hC (i) : MeasurableSet (C i) := hR.inter (hf (hB i))
  have hCfin (i) : μ (C i) < ∞ := (measure_mono Set.inter_subset_left).trans_lt hRfin
  have hCdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    exact ((hdisj hij).preimage f).mono Set.inter_subset_right Set.inter_subset_right
  let e := Fintype.equivFin ι
  have hind := hZ.iIndepFun_natCount (Fintype.card ι) (C ∘ e.symm)
    (fun i => hC _) (fun i => hCfin _) (by
      intro i j hij
      exact hCdisj (fun heq => hij (e.symm.injective heq)))
  have hind' := hind.precomp e.injective
  have hind'' : iIndepFun (fun i ω => (Z ω ∩ C i).encard.toNat) P := by
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using hind'
  apply hind''.congr
  intro i
  filter_upwards [hinj, hFpts] with ω hω hpts
  rw [FinitePointConfiguration.count_eq_encard_inter, hpts,
    encard_image_inter_of_injOn f _ hω, Set.inter_assoc]

/-- Every count in an almost surely injective image of a finite Poisson
restriction has the Poisson law of the corresponding preimage. -/
theorem IsPoissonPointProcess.hasLaw_mappedRestrictionConfiguration_count
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    {μ : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : μ R < ∞)
    (f : Plane → Plane) (hf : Measurable f)
    (hinj : ∀ᵐ ω ∂P, Set.InjOn f (Z ω ∩ R))
    (F : Ω → FinitePointConfiguration Plane)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = f '' (Z ω ∩ R))
    (B : Set Plane) (hB : MeasurableSet B) :
    HasLaw (fun ω => (F ω).count B) (poissonMeasure (μ (R ∩ f ⁻¹' B)).toNNReal) P := by
  apply (hZ.hasLaw_natCount (hR.inter (hf hB))
    ((measure_mono Set.inter_subset_left).trans_lt hRfin)).congr
  filter_upwards [hinj, hFpts] with ω hω hpts
  rw [FinitePointConfiguration.count_eq_encard_inter, hpts,
    encard_image_inter_of_injOn f _ hω, Set.inter_assoc]

/-- An almost surely injective image of a finite Poisson restriction has the
same configuration law as a Poisson restriction with the image intensity. -/
theorem IsPoissonPointProcess.map_mappedRestrictionConfiguration_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {Z : Ω → Set Plane} {Z' : Ω' → Set Plane}
    {μ μ' : Measure Plane} (hZ : IsPoissonPointProcess P Z μ)
    (hZ' : IsPoissonPointProcess P' Z' μ')
    (R R' : Set Plane) (hR : MeasurableSet R) (hR' : MeasurableSet R')
    (hRfin : μ R < ∞) (hRfin' : μ' R' < ∞)
    (f : Plane → Plane) (hf : Measurable f)
    (hinj : ∀ᵐ ω ∂P, Set.InjOn f (Z ω ∩ R))
    (hintensity : ∀ B : Set Plane, MeasurableSet B → μ (R ∩ f ⁻¹' B) = μ' (R' ∩ B))
    (F : Ω → FinitePointConfiguration Plane) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set Plane) = f '' (Z ω ∩ R))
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
      (hZ.iIndepFun_mappedRestrictionConfiguration_counts R hR hRfin f hf hinj F hFpts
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
    rw [(hZ.hasLaw_mappedRestrictionConfiguration_count R hR hRfin f hf hinj F hFpts _ hcell).map_eq,
      (hZ'.hasLaw_restrictionConfiguration_count R' hR' hRfin' F' hFpts' _ hcell).map_eq,
      hintensity _ hcell]

end ParetoPeeling
