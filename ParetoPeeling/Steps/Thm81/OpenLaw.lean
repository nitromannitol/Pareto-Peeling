import ParetoPeeling.Steps.Thm81.OccupancyLaw
import ParetoPeeling.Steps.Thm81.FacetTies
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Laws of countable unions of finite occupancy tests. -/

open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Equality of all finite intersection probabilities determines the
probability of a countable union. -/
theorem measure_iUnion_eq_of_finite_intersections {ι Ω Ω' : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsFiniteMeasure P] [IsFiniteMeasure P'] (A : ι → Set Ω) (A' : ι → Set Ω')
    (hA : ∀ i, MeasurableSet (A i)) (hA' : ∀ i, MeasurableSet (A' i))
    (hinter : ∀ t : Finset ι, P (⋂ i ∈ t, A i) = P' (⋂ i ∈ t, A' i)) :
    P (⋃ i, A i) = P' (⋃ i, A' i) := by
  classical
  have hfinite (t : Finset ι) : P (⋃ i ∈ t, A i) = P' (⋃ i ∈ t, A' i) := by
    have heq : P.real (⋃ i ∈ t, A i) = P'.real (⋃ i ∈ t, A' i) := by
      rw [measureReal_biUnion_eq_sum_powerset (fun i _ => hA i),
        measureReal_biUnion_eq_sum_powerset (fun i _ => hA' i)]
      apply Finset.sum_congr rfl
      intro u hu
      simp only [hinter, measureReal_def]
    have := congrArg ENNReal.ofReal heq
    rw [ofReal_measureReal (measure_ne_top _ _),
      ofReal_measureReal (measure_ne_top _ _)] at this
    exact this
  let F : Finset ι → Set Ω := fun t => ⋃ i ∈ t, A i
  let G : Finset ι → Set Ω' := fun t => ⋃ i ∈ t, A' i
  have hF : Monotone F := by
    intro s t hst
    exact biUnion_mono hst fun _ _ => Subset.rfl
  have hG : Monotone G := by
    intro s t hst
    exact biUnion_mono hst fun _ _ => Subset.rfl
  have hFU : (⋃ t, F t) = ⋃ i, A i := by
    ext x
    simp only [F, mem_iUnion]
    constructor
    · rintro ⟨t, i, hi, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨{i}, i, by simp, hx⟩
  have hGU : (⋃ t, G t) = ⋃ i, A' i := by
    ext x
    simp only [G, mem_iUnion]
    constructor
    · rintro ⟨t, i, hi, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨{i}, i, by simp, hx⟩
  rw [← hFU, ← hGU, hF.measure_iUnion, hG.measure_iUnion]
  exact iSup_congr hfinite

/-- Countable unions of finite occupancy tests have probabilities determined
by the intensity measure. -/
theorem poisson_iUnion_occupancy_eq {d n : ℕ} {ι Ω Ω' : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (C : ι → Fin n → Set (Space d)) (good : ι → Prop)
    (hC : ∀ i j, MeasurableSet (C i j)) (hfin : ∀ i j, μ (C i j) < ∞) :
    P (⋃ i, {ω | good i ∧ ∀ j, (X ω ∩ C i j).Nonempty}) =
      P' (⋃ i, {ω | good i ∧ ∀ j, (Y ω ∩ C i j).Nonempty}) := by
  classical
  let A : ι → Set Ω := fun i => {ω | good i ∧ ∀ j, (X ω ∩ C i j).Nonempty}
  let A' : ι → Set Ω' := fun i => {ω | good i ∧ ∀ j, (Y ω ∩ C i j).Nonempty}
  apply measure_iUnion_eq_of_finite_intersections P P' A A'
  · intro i
    change MeasurableSet ({ω | good i} ∩ {ω | ∀ j, (X ω ∩ C i j).Nonempty})
    have hm : MeasurableSet {ω : Ω | good i} := by
      by_cases h : good i <;> simp [h]
    exact hm.inter (poisson_measurable_cell_occupancy hX (C i) (hC i) (hfin i))
  · intro i
    change MeasurableSet ({ω | good i} ∩ {ω | ∀ j, (Y ω ∩ C i j).Nonempty})
    have hm : MeasurableSet {ω : Ω' | good i} := by
      by_cases h : good i <;> simp [h]
    exact hm.inter (poisson_measurable_cell_occupancy hY (C i) (hC i) (hfin i))
  · intro t
    by_cases hg : ∀ i ∈ t, good i
    · let L := t.toList.flatMap (fun i => List.ofFn (C i))
      have hL : ∀ D ∈ L, MeasurableSet D ∧ μ D < ∞ := by
        intro D hD
        simp only [L, List.mem_flatMap, Finset.mem_toList, List.mem_ofFn] at hD
        obtain ⟨i, hi, j, rfl⟩ := hD
        exact ⟨hC i j, hfin i j⟩
      have heX : (⋂ i ∈ t, A i) = voidOccupancyEvent X ∅ L := by
        ext ω
        simp only [A, voidOccupancyEvent, L, mem_iInter, mem_setOf_eq, inter_empty,
          List.mem_flatMap, Finset.mem_toList, List.mem_ofFn, true_and]
        constructor
        · intro h D ⟨i, hi, j, hj⟩
          subst D
          exact (h i hi).2 j
        · intro h i hi
          exact ⟨hg i hi, fun j => h (C i j) ⟨i, hi, j, rfl⟩⟩
      have heY : (⋂ i ∈ t, A' i) = voidOccupancyEvent Y ∅ L := by
        ext ω
        simp only [A', voidOccupancyEvent, L, mem_iInter, mem_setOf_eq, inter_empty,
          List.mem_flatMap, Finset.mem_toList, List.mem_ofFn, true_and]
        constructor
        · intro h D ⟨i, hi, j, hj⟩
          subst D
          exact (h i hi).2 j
        · intro h i hi
          exact ⟨hg i hi, fun j => h (C i j) ⟨i, hi, j, rfl⟩⟩
      rw [heX, heY]
      exact poisson_voidOccupancyEvent_eq hX hY ∅ L MeasurableSet.empty (by simp) hL
    · have heX : (⋂ i ∈ t, A i) = ∅ := by
        ext ω
        simp only [mem_iInter, mem_empty_iff_false, iff_false, A, mem_setOf_eq]
        exact fun h => hg (fun i hi => (h i hi).1)
      have heY : (⋂ i ∈ t, A' i) = ∅ := by
        ext ω
        simp only [mem_iInter, mem_empty_iff_false, iff_false, A', mem_setOf_eq]
        exact fun h => hg (fun i hi => (h i hi).1)
      rw [heX, heY, measure_empty, measure_empty]

/-- Open configurations are described by countably many basis-cell tests. -/
theorem open_configuration_eq_iUnion_occupancy {d n : ℕ} {T : Type*}
    (Z : T → Set (Space d)) (B : Set (Space d))
    (O : Set (Fin n → Space d)) (hO : IsOpen O) :
    {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ Z ω ∩ B) ∧ x ∈ O} =
      ⋃ V : Fin n → countableBasis (Space d),
        {ω | Set.univ.pi (fun i => (V i).1) ⊆ O ∧
          ∀ i, (Z ω ∩ (B ∩ (V i).1)).Nonempty} := by
  classical
  ext ω
  simp only [mem_setOf_eq, mem_iUnion]
  constructor
  · rintro ⟨x, hx, hxO⟩
    obtain ⟨W, hW, hWO⟩ := isOpen_pi_iff'.mp hO x hxO
    have hV (i : Fin n) := (isBasis_countableBasis (Space d)).exists_subset_of_mem_open
      (hW i).2 (hW i).1
    choose V hVbase hxV hVW using hV
    refine ⟨fun i => ⟨V i, hVbase i⟩, ?_, ?_⟩
    · exact (Set.pi_mono fun i _ => hVW i).trans hWO
    · intro i
      exact ⟨x i, (hx i).1, (hx i).2, hxV i⟩
  · rintro ⟨V, hsub, hocc⟩
    choose x hx using hocc
    refine ⟨x, fun i => ⟨(hx i).1, (hx i).2.1⟩, hsub ?_⟩
    exact fun i _ => (hx i).2.2

/-- Open finite-configuration events have the same probability for any two
Poisson clouds with the same intensity. -/
theorem poisson_open_configuration_eq {d n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞)
    (O : Set (Fin n → Space d)) (hO : IsOpen O) :
    P {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ X ω ∩ B) ∧ x ∈ O} =
      P' {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ Y ω ∩ B) ∧ x ∈ O} := by
  classical
  let ι := countableBasis (Space d)
  let C : (Fin n → ι) → Fin n → Set (Space d) := fun V i => B ∩ (V i).1
  let good : (Fin n → ι) → Prop := fun V => Set.univ.pi (fun i => (V i).1) ⊆ O
  rw [open_configuration_eq_iUnion_occupancy X B O hO,
    open_configuration_eq_iUnion_occupancy Y B O hO]
  exact poisson_iUnion_occupancy_eq hX hY C good
    (fun V i => hB.inter (isOpen_of_mem_countableBasis (V i).2).measurableSet)
    (fun V i => lt_of_le_of_lt (measure_mono inter_subset_left) hfin)

/-- Strict cone-chain events have the same probability for two Poisson
clouds with the same intensity. -/
theorem poisson_strict_cone_chain_eq {d n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞)
    (K : Set (Space d)) :
    P {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ X ω ∩ B) ∧
      ∀ i j, i < j → x j - x i ∈ interior K} =
    P' {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ Y ω ∩ B) ∧
      ∀ i j, i < j → x j - x i ∈ interior K} :=
  poisson_open_configuration_eq hX hY B hB hfin _ (isOpen_strict_cone_chain K)

/-- For clouds in general position, signed-cone chain lengths have a law
determined by the intensity measure. -/
theorem poisson_linf_chain_law_eq_of_ae_no_facet_ties {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞)
    (k : Fin d) (s : Bool)
    (htiesX : ∀ᵐ ω ∂P, ∀ x ∈ X ω ∩ B, ∀ y ∈ X ω ∩ B,
      x ≠ y → ConeLE (linfCone k s) x y → y - x ∈ interior (linfCone k s))
    (htiesY : ∀ᵐ ω ∂P', ∀ x ∈ Y ω ∩ B, ∀ y ∈ Y ω ∩ B,
      x ≠ y → ConeLE (linfCone k s) x y → y - x ∈ interior (linfCone k s)) :
    P.map (fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat) =
      P'.map (fun ω => (coneLongestChain (linfCone k s) (Y ω ∩ B)).toNat) := by
  let f := fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat
  let g := fun ω => (coneLongestChain (linfCone k s) (Y ω ∩ B)).toNat
  have hx (n : ℕ) : {ω | n ≤ f ω} =ᵐ[P]
      {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ X ω ∩ B) ∧
        ∀ i j, i < j → x j - x i ∈ interior (linfCone k s)} := by
    filter_upwards [poisson_ae_finite_inter hX hB hfin, htiesX] with ω hf ht
    exact propext (coneLongestChain_toNat_ge_iff_strict (n := n) k s (X ω ∩ B) hf
      (zero_not_mem_interior_linfCone k s) ht)
  have hy (n : ℕ) : {ω | n ≤ g ω} =ᵐ[P']
      {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ Y ω ∩ B) ∧
        ∀ i j, i < j → x j - x i ∈ interior (linfCone k s)} := by
    filter_upwards [poisson_ae_finite_inter hY hB hfin, htiesY] with ω hf ht
    exact propext (coneLongestChain_toNat_ge_iff_strict (n := n) k s (Y ω ∩ B) hf
      (zero_not_mem_interior_linfCone k s) ht)
  apply (nat_ae_law_eq_of_upper_tail_events f g ?_ ?_ ?_).2.2
  · intro n
    exact (poisson_measurable_strict_cone_chain (n := n) hX B hB hfin _).nullMeasurableSet.congr (hx n).symm
  · intro n
    exact (poisson_measurable_strict_cone_chain (n := n) hY B hB hfin _).nullMeasurableSet.congr (hy n).symm
  · intro n
    calc
      P {ω | n ≤ f ω} = P {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ X ω ∩ B) ∧
          ∀ i j, i < j → x j - x i ∈ interior (linfCone k s)} := measure_congr (hx n)
      _ = P' {ω | ∃ x : Fin n → Space d, (∀ i, x i ∈ Y ω ∩ B) ∧
          ∀ i j, i < j → x j - x i ∈ interior (linfCone k s)} :=
        poisson_strict_cone_chain_eq hX hY B hB hfin _
      _ = P' {ω | n ≤ g ω} := (measure_congr (hy n)).symm

end ParetoPeeling.HigherDim
