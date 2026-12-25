import ParetoPeeling.Steps.Thm81.SmallMassCompactCover

/-! Finite disjoint partitions with small cell masses. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A measurable finite-mass subset of a compact set has finite measurable
partitions whose maximum cell mass is arbitrarily small. -/
theorem exists_small_mass_finite_partition {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α}
    [IsLocallyFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    [NullSingletonClass μ] (D K : Set α) (hD : MeasurableSet D)
    (hfin : μ D < ∞) (hK : IsCompact K) (hDK : D ⊆ K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (C : Fin n → Set α),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (⋃ i, C i) = D ∧ (∀ i, μ (C i) < ∞) ∧
      (∀ i, (μ (C i)).toReal ≤ ε) ∧
      (∑ i, (μ (C i)).toReal ^ 2) ≤ ε * (μ D).toReal := by
  classical
  obtain ⟨n, V, hVopen, hcover, hVsmall⟩ :=
    exists_finite_open_cover_small_mass (μ := μ) K hK (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  let B : Fin n → Set α := fun i => D ∩ V i
  let C : Fin n → Set α := disjointed B
  have hB : ∀ i, MeasurableSet (B i) := fun i => hD.inter (hVopen i).measurableSet
  have hCm : ∀ i, MeasurableSet (C i) := by
    intro i
    exact disjointedRec (fun _ _ ht => MeasurableSet.diff ht (hB _)) (hB i)
  have hdis : Pairwise (Function.onFun Disjoint C) := disjoint_disjointed B
  have hCD : ∀ i, C i ⊆ D := fun i => (disjointed_subset B i).trans inter_subset_left
  have hcv : (⋃ i, C i) = D := by
    rw [show (⋃ i, C i) = ⋃ i, B i from iUnion_disjointed]
    ext x
    simp only [B, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨i, hx, _⟩; exact hx
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (hDK hx))
      exact ⟨i, hx, hi⟩
  have hcf : ∀ i, μ (C i) < ∞ := fun i => (measure_mono (hCD i)).trans_lt hfin
  have hsmall : ∀ i, (μ (C i)).toReal ≤ ε := by
    intro i
    have hsub : C i ⊆ V i := (disjointed_subset B i).trans inter_subset_right
    have hle : μ (C i) ≤ ENNReal.ofReal ε := (measure_mono hsub).trans (hVsmall i).le
    have hreal := (ENNReal.toReal_le_toReal (hcf i).ne ENNReal.ofReal_ne_top).2 hle
    simpa [ENNReal.toReal_ofReal hε.le] using hreal
  have hsum : (∑ i, (μ (C i)).toReal) = (μ D).toReal := by
    have h := measureReal_iUnion_fintype hdis hCm (fun i => (hcf i).ne)
    simpa [measureReal_def, hcv] using h.symm
  refine ⟨n, C, hCm, hdis, hcv, hcf, hsmall, ?_⟩
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hn : 0 ≤ (μ (C i)).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_nonneg hn (sub_nonneg.mpr (hsmall i))]

end ParetoPeeling.HigherDim
