import ParetoPeeling.Steps.Sec3.HammersleyFiniteSourceConfiguration
import ParetoPeeling.Steps.Sec3.PoissonConfigurationUniqueness
import ParetoPeeling.Steps.Sec3.HammersleyUniformParticles

/-! # Law of a bounded Poisson source configuration

A bounded restriction of the projected Poisson source process has the same
law as a Poisson number of independent uniform particles on the interval.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- A finite configuration count is the cardinality of its intersection
with the counted set. -/
theorem FinitePointConfiguration.count_eq_encard_inter {α : Type*} (A : FinitePointConfiguration α) (B : Set α) :
    A.count B = (((A.points : Set α) ∩ B).encard).toNat := by
  classical
  have hset : ((A.points.filter (fun x => x ∈ B) : Finset α) : Set α) =
      (A.points : Set α) ∩ B := by ext x; simp
  rw [← hset, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_coe]
  rfl

/-- The uniform sampling parameter equals the source intensity of the
intersection with the interval. -/
theorem hammersley_source_parameter (γ L : ℝ) (hγ : 0 ≤ γ) (hL : 0 < L)
    (B : Set ℝ) :
    (Real.toNNReal (γ * L)) * ((realIntervalLaw L) B).toNNReal =
      (Real.toNNReal γ) * ((volume : Measure ℝ) (B ∩ Ioc 0 L)).toNNReal := by
  apply NNReal.eq
  simp only [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal _ hγ,
    Real.coe_toNNReal _ (mul_nonneg hγ hL.le)]
  change γ * L * ((realIntervalLaw L) B).toReal = γ * ((volume : Measure ℝ) (B ∩ Ioc 0 L)).toReal
  rw [realIntervalLaw, ProbabilityTheory.cond_apply measurableSet_Ioc, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hL.le)]
  simp only [sub_zero, Set.inter_comm (Ioc 0 L) B]
  field_simp

/-- Any measurable finite-configuration version of the bounded source set
has the uniform Poisson configuration law. -/
theorem IsPoissonPointProcess.map_sourceConfiguration_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ) (hγ : 0 ≤ γ) (hL : 0 < L)
    (F : Ω → FinitePointConfiguration ℝ) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) γ ∩ Iic L) :
    P.map F = poissonConfigurationLaw ⟨γ * L, mul_nonneg hγ hL.le⟩ (realIntervalLaw L) := by
  classical
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let r : ℝ≥0 := ⟨γ * L, mul_nonneg hγ hL.le⟩
  let μ := P.map F
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hcount (B : Set ℝ) : ∀ᵐ ω ∂P, (F ω).count B =
      (hammersleyPoissonSources (Z ω) γ ∩ (B ∩ Ioc 0 L)).encard.toNat := by
    filter_upwards [hFpts] with ω hω
    have hset : (hammersleyPoissonSources (Z ω) γ ∩ Iic L) ∩ B =
        hammersleyPoissonSources (Z ω) γ ∩ (B ∩ Ioc 0 L) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨hx, hxL⟩, hxB⟩
        exact ⟨hx, hxB, hammersleyPoissonSources_subset_Ioi (Z ω) γ hx, hxL⟩
      · rintro ⟨hx, hxB, hx0, hxL⟩
        exact ⟨⟨hx, hxL⟩, hxB⟩
    rw [FinitePointConfiguration.count_eq_encard_inter, hω, hset]
  have hvolume (B : Set ℝ) : (volume : Measure ℝ) (B ∩ Ioc 0 L) < ∞ :=
    (measure_mono Set.inter_subset_right).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  change μ = poissonConfigurationLaw r ν
  apply poissonConfigurationLaw_unique μ r ν (realIntervalLaw_singleton L)
  · intro ι _ B hB hdisj
    let C : ι → Set ℝ := fun i => B i ∩ Ioc 0 L
    have hC (i : ι) : MeasurableSet (C i) := (hB i).inter measurableSet_Ioc
    have hCpos (i : ι) : C i ⊆ Ioi 0 := fun x hx => hx.2.1
    have hCdisj : Pairwise (Function.onFun Disjoint C) := by
      intro i j hij
      exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hind := hZ.iIndepFun_hammersleySourceCounts_fintype γ C hC hCpos (fun i => hvolume (B i)) hCdisj
    have hindF : iIndepFun (fun i ω => (F ω).count (B i)) P := by
      apply hind.congr
      intro i
      filter_upwards [hcount (B i)] with ω hω
      exact hω.symm
    have hm (i : ι) : Measurable (fun A : FinitePointConfiguration ℝ => A.count (B i)) :=
      FinitePointConfiguration.measurable_count (hB i)
    have ht : Measurable (fun A : FinitePointConfiguration ℝ => fun i => A.count (B i)) :=
      measurable_pi_lambda _ hm
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).2
    change (P.map F).map (fun A i => A.count (B i)) = _
    rw [Measure.map_map ht hF]
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hm i).comp hF).aemeasurable)).1 hindF
    change P.map (fun ω i => (F ω).count (B i)) = _ at hmap
    change P.map (fun ω i => (F ω).count (B i)) = _
    rw [hmap]
    congr 1
    funext i
    exact (Measure.map_map (hm i) hF).symm
  · intro B hB
    let C := B ∩ Ioc 0 L
    have hC : MeasurableSet C := hB.inter measurableSet_Ioc
    have hCpos : C ⊆ Ioi 0 := fun x hx => hx.2.1
    have hsrc := hZ.hasLaw_hammersleySourceCount γ hγ hC hCpos (hvolume B)
    have hFcount : HasLaw (fun ω => (F ω).count B)
        (poissonMeasure (⟨γ, hγ⟩ * ((volume : Measure ℝ) C).toNNReal)) P :=
      hsrc.congr (hcount B)
    have hp := hammersley_source_parameter γ L hγ hL B
    simp only [Real.toNNReal_of_nonneg hγ, Real.toNNReal_of_nonneg (mul_nonneg hγ hL.le)] at hp
    change r * (ν B).toNNReal = ⟨γ, hγ⟩ * ((volume : Measure ℝ) C).toNNReal at hp
    rw [← hp] at hFcount
    change (P.map F).map (fun A => A.count B) = _
    rw [Measure.map_map (FinitePointConfiguration.measurable_count hB) hF]
    exact hFcount.map_eq

/-- The bounded source process has a measurable representative with the
uniform Poisson configuration law. -/
theorem IsPoissonPointProcess.exists_sourceConfiguration_with_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ) (hγ : 0 ≤ γ) (hL : 0 < L) :
    ∃ F : Ω → FinitePointConfiguration ℝ, Measurable F ∧
      P.map F = poissonConfigurationLaw ⟨γ * L, mul_nonneg hγ hL.le⟩ (realIntervalLaw L) ∧
      ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) γ ∩ Iic L := by
  obtain ⟨F, hF, hFpts⟩ := hZ.exists_measurable_sourceConfiguration γ L
  exact ⟨F, hF, hZ.map_sourceConfiguration_eq γ L hγ hL F hF hFpts, hFpts⟩

end ParetoPeeling
