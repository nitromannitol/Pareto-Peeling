import ParetoPeeling.Steps.Thm81.IndependentPairedEvents

/-! Independence of singleton selectors on disjoint Poisson cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Singleton selectors of finitely many disjoint finite-intensity Poisson
cells are independent. -/
theorem poisson_iIndepFun_singletonCellOutput {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (C : ι → Set (Space d))
    (hC : ∀ i, MeasurableSet (C i)) (hfin : ∀ i, μ (C i) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint C)) :
    iIndepFun (fun i ω => singletonCellOutput (X ω ∩ C i)) P := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s V hV
  let U : ι → Set (Space d) := fun i =>
    if i ∈ s then
      if Sum.inr () ∈ V i then (Sum.inl ⁻¹' V i)ᶜ else Sum.inl ⁻¹' V i
    else ∅
  have hU : ∀ i, MeasurableSet (U i) := by
    intro i
    by_cases hi : i ∈ s
    · have hm : MeasurableSet (Sum.inl ⁻¹' V i) := (hV i hi).preimage measurable_inl
      by_cases hr : Sum.inr () ∈ V i <;> simp [U, hi, hr, hm, hm.compl]
    · simp [U, hi]
  let cnt : ι × Bool → Ω → ℕ∞ := fun p ω =>
    (X ω ∩ (if p.2 then C p.1 ∩ U p.1 else C p.1 \ U p.1)).encard
  let A : ι × Bool → Set Ω := fun p => cnt p ⁻¹' {if p.2 then 1 else 0}
  have hc := poisson_iIndepFun_split_cell_counts hX C U hC hU hfin hdisj
  have hm : ∀ p, Measurable (cnt p) := by
    rintro ⟨i, b⟩
    cases b <;> simp only [cnt, Bool.false_eq_true, ↓reduceIte]
    · exact hX.measurable_encard_inter _ ((hC i).diff (hU i))
        ((measure_mono sdiff_subset).trans_lt (hfin i))
    · exact hX.measurable_encard_inter _ ((hC i).inter (hU i))
        ((measure_mono inter_subset_left).trans_lt (hfin i))
  have hAm : ∀ p, MeasurableSet (A p) := fun p =>
    (measurableSet_singleton _).preimage (hm p)
  have hAi : iIndepSet A P := by
    apply (iIndepSet_iff_meas_biInter hAm).2
    intro t
    exact hc.measure_inter_preimage_eq_mul t (sets := fun p => {if p.2 then 1 else 0})
      (fun p hp => measurableSet_singleton _)
  let E : ι → Set Ω := fun i => A (i, false) ∩ A (i, true)
  have hE : iIndepSet E P := iIndepSet_pair_inter A hAm hAi
  have hgen := (iIndepSet_iff_iIndep E P).1 hE
  apply hgen.meas_biInter
  intro i hi
  have hbase : MeasurableSet[MeasurableSpace.generateFrom {E i}] (E i) :=
    MeasurableSpace.measurableSet_generateFrom (by simp)
  have hd (ω : Ω) (W : Set (Space d)) : (X ω ∩ C i) \ W = X ω ∩ (C i \ W) := by
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  by_cases hr : Sum.inr () ∈ V i
  · have heq : (fun ω => singletonCellOutput (X ω ∩ C i)) ⁻¹' V i = (E i)ᶜ := by
      ext ω
      simp only [mem_preimage, mem_compl_iff, E, A, cnt, Bool.false_eq_true,
        ↓reduceIte, mem_inter_iff, mem_singleton_iff]
      rw [singletonCellOutput_mem_iff_not_split_counts _ _ hr]
      simp only [U, hi, hr, ↓reduceIte, inter_assoc]
      rw [hd]
      tauto
    rw [heq]
    exact hbase.compl
  · have heq : (fun ω => singletonCellOutput (X ω ∩ C i)) ⁻¹' V i = E i := by
      ext ω
      have hleft : singletonCellOutput (X ω ∩ C i) ∈ V i ↔
          singletonCellOutput (X ω ∩ C i) ∈ Sum.inl '' (Sum.inl ⁻¹' V i) := by
        cases hz : singletonCellOutput (X ω ∩ C i) with
        | inl z => simp
        | inr z => cases z; simp [hr]
      rw [mem_preimage, hleft, singletonCellOutput_inl_iff_split_counts]
      simp only [E, A, cnt, Bool.false_eq_true, ↓reduceIte, mem_inter_iff,
        mem_preimage, mem_singleton_iff, U, hi, hr, inter_assoc]
      rw [hd]
      tauto
    rw [heq]
    exact hbase

end ParetoPeeling.HigherDim
