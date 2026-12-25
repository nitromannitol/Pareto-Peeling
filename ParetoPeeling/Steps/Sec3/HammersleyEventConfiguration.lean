import ParetoPeeling.Steps.Sec3.PoissonMappedRestriction
import ParetoPeeling.Steps.Sec3.HammersleyCoupledPoissonCloud
import ParetoPeeling.Steps.Sec3.HammersleySourceEventConfigurationIndependence

/-! # Finite Hammersley event configurations

A finite time-space strip of a planar Poisson cloud gives a measurable
configuration of updates and sinks, with sinks marked on a separate line.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace ParetoPeeling

/-- Encode a negative spatial coordinate as a sink, and retain a positive
spatial coordinate as an update. -/
noncomputable def hammersleyEventPoint (z : Plane) : Plane :=
  pt (z 0) (if z 1 ≤ 0 then -1 else z 1)

/-- The event encoding is measurable. -/
theorem measurable_hammersleyEventPoint : Measurable hammersleyEventPoint := by
  have hcoord (i : Fin 2) : Measurable (fun z : Plane => z i) :=
    (measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable
  have hloc : Measurable (fun z : Plane => if z 1 ≤ 0 then (-1 : ℝ) else z 1) :=
    Measurable.ite (measurableSet_le (hcoord 1) measurable_const) measurable_const (hcoord 1)
  have hpair : Measurable (fun z : Plane => (z 0, if z 1 ≤ 0 then (-1 : ℝ) else z 1)) :=
    (hcoord 0).prodMk hloc
  exact measurable_planarPoint.comp hpair

/-- The event encoding is injective on any set with distinct time coordinates. -/
theorem hammersleyEventPoint_injOn {A : Set Plane}
    (hties : ∀ p ∈ A, ∀ q ∈ A, p 0 = q 0 → p = q) :
    Set.InjOn hammersleyEventPoint A := by
  intro x hx y hy hxy
  apply hties x hx y hy
  have h := congrArg (fun z : Plane => z 0) hxy
  simpa [hammersleyEventPoint] using h

/-- The event encoding is almost surely injective on a planar Poisson cloud. -/
theorem IsPoissonPointProcess.ae_hammersleyEventPoint_injOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) :
    ∀ᵐ ω ∂P, Set.InjOn hammersleyEventPoint (Z ω) := by
  have ht := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [ht] with ω hω
  exact hammersleyEventPoint_injOn (fun p hp q hq h => hω p hp q hq (Or.inl h))

/-- Every finite time-space strip has a measurable configuration of encoded
Hammersley events. -/
theorem IsPoissonPointProcess.exists_hammersleyEventConfiguration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T L rate : ℝ) :
    ∃ F : Ω → FinitePointConfiguration Plane, Measurable F ∧
      ∀ᵐ ω ∂P, ((F ω).points : Set Plane) =
        hammersleyEventPoint '' (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L)) := by
  let R := planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L)
  have hR : MeasurableSet R := measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
  have hRfin : (volume : Measure Plane) R < ∞ := by
    rw [show R = planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L) from rfl,
      volume_planarCoordinateSet_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hinj : ∀ᵐ ω ∂P, Set.InjOn hammersleyEventPoint (Z ω ∩ R) := by
    filter_upwards [hZ.ae_hammersleyEventPoint_injOn] with ω hω
    exact hω.mono Set.inter_subset_left
  exact hZ.exists_measurable_mappedRestrictionConfiguration R hR hRfin
    hammersleyEventPoint measurable_hammersleyEventPoint hinj

/-- Inside the update box, the encoded cloud has unit planar intensity. -/
theorem hammersleyEventPoint_update_intensity
    (T L rate a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
    (hc : 0 ≤ c) (hd : d ≤ L) (hrate : 0 < rate) :
    (volume : Measure Plane)
      (planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L) ∩
        hammersleyEventPoint ⁻¹' planarCoordinateSet (Ioc a b) (Ioc c d)) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have hset : planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L) ∩
      hammersleyEventPoint ⁻¹' planarCoordinateSet (Ioc a b) (Ioc c d) =
      planarCoordinateSet (Ioc a b) (Ioc c d) := by
    ext z
    simp only [mem_inter_iff, planarCoordinateSet, mem_setOf_eq, mem_Ioc, mem_preimage,
      hammersleyEventPoint, pt_zero, pt_one]
    by_cases hz : z 1 ≤ 0
    · simp only [hz, if_pos]
      constructor
      · intro h
        linarith
      · intro h
        linarith
    · simp only [hz, if_false]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro ⟨⟨hza, hzb⟩, hzc, hzd⟩
        refine ⟨⟨⟨lt_of_le_of_lt ha hza, hzb.trans hb⟩, ?_, hzd.trans hd⟩, ⟨hza, hzb⟩, hzc, hzd⟩
        have hr : (-(1 / rate)) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hrate.le)
        exact lt_of_le_of_lt hr (lt_of_not_ge hz)
  rw [hset, volume_planarCoordinateSet_Ioc]

/-- On the sink line, the encoded cloud has intensity `1 / rate` per unit
of time. -/
theorem hammersleyEventPoint_sink_intensity
    (T L rate a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T)
    (hL : 0 ≤ L) :
    (volume : Measure Plane)
      (planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L) ∩
        hammersleyEventPoint ⁻¹' planarCoordinateSet (Ioc a b) {-1}) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / rate) := by
  have hset : planarCoordinateSet (Ioc 0 T) (Ioc (-(1 / rate)) L) ∩
      hammersleyEventPoint ⁻¹' planarCoordinateSet (Ioc a b) {-1} =
      planarCoordinateSet (Ioc a b) (Ioc (-(1 / rate)) 0) := by
    ext z
    simp only [mem_inter_iff, planarCoordinateSet, mem_setOf_eq, mem_Ioc, mem_preimage,
      mem_singleton_iff, hammersleyEventPoint, pt_zero, pt_one]
    by_cases hz : z 1 ≤ 0
    · simp only [hz, if_pos, and_true]
      constructor
      · rintro ⟨⟨_, hneg, _⟩, htime⟩
        exact ⟨htime, hneg⟩
      · rintro ⟨⟨hza, hzb⟩, hneg⟩
        exact ⟨⟨⟨lt_of_le_of_lt ha hza, hzb.trans hb⟩, hneg, hz.trans hL⟩, hza, hzb⟩
    · simp only [hz, if_false]
      constructor
      · intro h
        rcases h with ⟨_, _, heq⟩
        linarith
      · simp
  rw [hset, volume_planarCoordinateSet_Ioc]
  simp only [sub_neg_eq_add, zero_add]

/-- A bounded source configuration is independent of any almost surely
injective image of a finite positive-time Poisson restriction. -/
theorem IsPoissonPointProcess.indepFun_source_mappedFutureConfigurations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ L : ℝ)
    (F : Ω → FinitePointConfiguration ℝ) (hF : Measurable F)
    (hFpts : ∀ᵐ ω ∂P, ((F ω).points : Set ℝ) = hammersleyPoissonSources (Z ω) γ ∩ Iic L)
    (R : Set Plane) (hR : MeasurableSet R) (hRfin : (volume : Measure Plane) R < ∞)
    (hRpos : ∀ z ∈ R, 0 < z 0) (f : Plane → Plane) (hf : Measurable f)
    (hinj : ∀ᵐ ω ∂P, Set.InjOn f (Z ω ∩ R))
    (G : Ω → FinitePointConfiguration Plane) (hG : Measurable G)
    (hGpts : ∀ᵐ ω ∂P, ((G ω).points : Set Plane) = f '' (Z ω ∩ R)) : IndepFun F G P := by
  classical
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  apply FinitePointConfiguration.indepFun_of_independentCellCounts P F G hF hG
  intro k m B C hB hC
  let e := Fintype.equivFin (Fin k → Bool)
  let g := Fintype.equivFin (Fin m → Bool)
  let B' : Fin (Fintype.card (Fin k → Bool)) → Set ℝ := fun i => finiteCountCell B (e.symm i)
  let C' : Fin (Fintype.card (Fin m → Bool)) → Set Plane :=
    fun j => R ∩ f ⁻¹' finiteCountCell C (g.symm j)
  have hB' (i) : MeasurableSet (B' i) := measurableSet_finiteCountCell B hB _
  have hC' (j) : MeasurableSet (C' j) := hR.inter (hf (measurableSet_finiteCountCell C hC _))
  have hdB : Pairwise (Function.onFun Disjoint B') := by
    intro i j hij
    exact pairwise_disjoint_finiteCountCell B (fun heq => hij (e.symm.injective heq))
  have hdC : Pairwise (Function.onFun Disjoint C') := by
    intro i j hij
    exact ((pairwise_disjoint_finiteCountCell C (fun heq => hij (g.symm.injective heq))).preimage f).mono
      Set.inter_subset_right Set.inter_subset_right
  have hind := hZ.iIndepFun_finiteSource_future_counts γ L F hFpts _ _ B' C' hB' hdB hC'
    (fun j => (measure_mono Set.inter_subset_left).trans_lt hRfin)
    (fun j z hz => hRpos z hz.1) hdC
  let E := (e.sumCongr g).trans finSumFinEquiv
  have hind' := hind.precomp E.injective
  have hind'' : iIndepFun (fun (i : (Fin k → Bool) ⊕ (Fin m → Bool)) ω =>
      Sum.elim (fun σ => (F ω).count (finiteCountCell B σ))
        (fun σ => (Z ω ∩ (R ∩ f ⁻¹' finiteCountCell C σ)).encard.toNat) i) P := by
    convert hind' using 1
    funext i
    cases i with
    | inl i =>
      funext ω
      simp [E, B', finSumFinEquiv_apply_left]
    | inr j =>
      funext ω
      simp [E, C', finSumFinEquiv_apply_right]
  apply hind''.congr
  intro i
  cases i with
  | inl i => filter_upwards [] with ω; rfl
  | inr j =>
    filter_upwards [hinj, hGpts] with ω hω hpts
    simp only [Sum.elim_inr]
    rw [FinitePointConfiguration.count_eq_encard_inter, hpts,
      encard_image_inter_of_injOn f _ hω, Set.inter_assoc]

end ParetoPeeling
