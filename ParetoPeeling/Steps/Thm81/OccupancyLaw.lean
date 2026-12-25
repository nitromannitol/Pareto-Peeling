import ParetoPeeling.Steps.Thm81.CellChains

/-! Laws of finite occupancy tests with overlapping cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A void test together with finitely many occupancy tests. -/
def voidOccupancyEvent {d : ℕ} {Ω : Type*} (X : Ω → Set (Space d))
    (D : Set (Space d)) (L : List (Set (Space d))) : Set Ω :=
  {ω | X ω ∩ D = ∅ ∧ ∀ B ∈ L, (X ω ∩ B).Nonempty}

/-- Finite void and occupancy tests are measurable. -/
theorem poisson_measurable_voidOccupancyEvent {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (hX : IsPoissonPointProcess P X μ)
    (D : Set (Space d)) (L : List (Set (Space d)))
    (hD : MeasurableSet D) (hDfin : μ D < ∞)
    (hL : ∀ B ∈ L, MeasurableSet B ∧ μ B < ∞) :
    MeasurableSet (voidOccupancyEvent X D L) := by
  classical
  have hv : MeasurableSet {ω | X ω ∩ D = ∅} := by
    convert (measurableSet_singleton (0 : ℕ∞)).preimage (hX.measurable_encard_inter D hD hDfin) using 1
    ext ω
    simp [Set.encard_eq_zero]
  have ho (B : Set (Space d)) (hB : MeasurableSet B) (hf : μ B < ∞) :
      MeasurableSet {ω | (X ω ∩ B).Nonempty} := by
    convert (measurableSet_singleton (0 : ℕ∞)).compl.preimage (hX.measurable_encard_inter B hB hf) using 1
    ext ω
    simp [Set.nonempty_iff_ne_empty]
  have he : voidOccupancyEvent X D L =
      {ω | X ω ∩ D = ∅} ∩ ⋂ B ∈ L.toFinset, {ω | (X ω ∩ B).Nonempty} := by
    ext ω
    simp [voidOccupancyEvent]
  rw [he]
  exact hv.inter (MeasurableSet.biInter L.toFinset.finite_toSet.countable fun B hB =>
    ho B (hL B (List.mem_toFinset.mp hB)).1 (hL B (List.mem_toFinset.mp hB)).2)

/-- Void and occupancy tests have the same probability for Poisson clouds
with the same intensity, even when their cells overlap. -/
theorem poisson_voidOccupancyEvent_eq {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (D : Set (Space d)) (L : List (Set (Space d)))
    (hD : MeasurableSet D) (hDfin : μ D < ∞)
    (hL : ∀ B ∈ L, MeasurableSet B ∧ μ B < ∞) :
    P (voidOccupancyEvent X D L) = P' (voidOccupancyEvent Y D L) := by
  classical
  induction L generalizing D with
  | nil =>
    have hx := (hX.hasLaw_encard_inter D hD hDfin).measure_eq
      (p := fun n : ℕ∞ => n = 0) (MeasurableSet.of_discrete)
    have hy := (hY.hasLaw_encard_inter D hD hDfin).measure_eq
      (p := fun n : ℕ∞ => n = 0) (MeasurableSet.of_discrete)
    simpa [voidOccupancyEvent, Set.encard_eq_zero] using hx.trans hy.symm
  | cons B L ih =>
    have hB := hL B (by simp)
    have htail : ∀ C ∈ L, MeasurableSet C ∧ μ C < ∞ := by
      intro C hC
      exact hL C (by simp [hC])
    have heqX : voidOccupancyEvent X D (B :: L) =
        voidOccupancyEvent X D L \ voidOccupancyEvent X (D ∪ B) L := by
      ext ω
      simp [voidOccupancyEvent, Set.inter_union_distrib_left,
        Set.nonempty_iff_ne_empty]
      tauto
    have heqY : voidOccupancyEvent Y D (B :: L) =
        voidOccupancyEvent Y D L \ voidOccupancyEvent Y (D ∪ B) L := by
      ext ω
      simp [voidOccupancyEvent, Set.inter_union_distrib_left,
        Set.nonempty_iff_ne_empty]
      tauto
    have hsubX : voidOccupancyEvent X (D ∪ B) L ⊆ voidOccupancyEvent X D L := by
      intro ω hω
      exact ⟨Set.eq_empty_of_subset_empty (hω.1 ▸ (Set.inter_subset_inter_right _ Set.subset_union_left)), hω.2⟩
    have hsubY : voidOccupancyEvent Y (D ∪ B) L ⊆ voidOccupancyEvent Y D L := by
      intro ω hω
      exact ⟨Set.eq_empty_of_subset_empty (hω.1 ▸ (Set.inter_subset_inter_right _ Set.subset_union_left)), hω.2⟩
    have hmX := poisson_measurable_voidOccupancyEvent hX (D ∪ B) L (hD.union hB.1)
      (measure_union_lt_top hDfin hB.2) htail
    have hmY := poisson_measurable_voidOccupancyEvent hY (D ∪ B) L (hD.union hB.1)
      (measure_union_lt_top hDfin hB.2) htail
    rw [heqX, heqY, measure_sdiff hsubX hmX.nullMeasurableSet (measure_ne_top _ _),
      measure_sdiff hsubY hmY.nullMeasurableSet (measure_ne_top _ _),
      ih D hD hDfin htail, ih (D ∪ B) (hD.union hB.1) (measure_union_lt_top hDfin hB.2) htail]

/-- Simultaneous occupancy has a law determined by the intensity, without
any disjointness condition on the cells. -/
theorem poisson_cell_occupancy_eq_any {d n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (B : Fin n → Set (Space d)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, μ (B i) < ∞) :
    P {ω | ∀ i, (X ω ∩ B i).Nonempty} = P' {ω | ∀ i, (Y ω ∩ B i).Nonempty} := by
  have hL : ∀ C ∈ List.ofFn B, MeasurableSet C ∧ μ C < ∞ := by
    intro C hC
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC
    exact ⟨hB i, hfin i⟩
  simpa [voidOccupancyEvent, List.mem_ofFn] using
    poisson_voidOccupancyEvent_eq hX hY ∅ (List.ofFn B) MeasurableSet.empty (by simp) hL

end ParetoPeeling.HigherDim
