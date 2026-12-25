import ParetoPeeling.Steps.Thm81.PoissonCellCollisionBound

/-! Measurable one-point selectors from Poisson cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Retain the unique point of a singleton cell, and output the empty-trial
marker for every other cell configuration. -/
noncomputable def singletonCellOutput {β : Type*} (A : Set β) : β ⊕ Unit := by
  classical
  exact if h : A.encard = 1 then Sum.inl (Classical.choose (Set.encard_eq_one.mp h))
    else Sum.inr ()

/-- A singleton cell outputs a point in `U` exactly when its point lies in `U`. -/
theorem singletonCellOutput_inl_iff {β : Type*} (A U : Set β) :
    singletonCellOutput A ∈ Sum.inl '' U ↔ A.encard = 1 ∧ (A ∩ U).Nonempty := by
  classical
  by_cases h : A.encard = 1
  · obtain ⟨z, hz⟩ := Set.encard_eq_one.mp h
    have hpick : A = {Classical.choose (Set.encard_eq_one.mp h)} :=
      Classical.choose_spec (Set.encard_eq_one.mp h)
    have hin : Classical.choose (Set.encard_eq_one.mp h) ∈ A :=
      hpick.symm.subset (Set.mem_singleton _)
    have huniq : ∀ y ∈ A, y = Classical.choose (Set.encard_eq_one.mp h) := by
      intro y hy
      exact Set.mem_singleton_iff.mp (hpick.subset hy)
    simp only [singletonCellOutput, h, ↓reduceDIte, true_and, mem_image,
      Sum.inl.injEq]
    constructor
    · rintro ⟨y, hy, heq⟩
      exact ⟨_, hin, heq ▸ hy⟩
    · rintro ⟨y, hyA, hyU⟩
      exact ⟨_, (huniq y hyA) ▸ hyU, rfl⟩
  · simp [singletonCellOutput, h]

/-- A one-point selector in a finite-intensity Poisson cell is measurable. -/
theorem poisson_measurable_singletonCellOutput {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (hX : IsPoissonPointProcess P X μ)
    (B : Set (Space d)) (hB : MeasurableSet B) (hfin : μ B < ∞) :
    Measurable (fun ω => singletonCellOutput (X ω ∩ B)) := by
  classical
  intro V hV
  let U : Set (Space d) := Sum.inl ⁻¹' V
  have hU : MeasurableSet U := hV.preimage measurable_inl
  have hfin' : μ (B ∩ U) < ∞ := (measure_mono inter_subset_left).trans_lt hfin
  have hone : MeasurableSet {ω | (X ω ∩ B).encard = 1} :=
    (measurableSet_singleton (1 : ℕ∞)).preimage (hX.measurable_encard_inter B hB hfin)
  have hocc : MeasurableSet {ω | (X ω ∩ B ∩ U).Nonempty} := by
    have hm := (measurableSet_singleton (0 : ℕ∞)).compl.preimage
      (hX.measurable_encard_inter (B ∩ U) (hB.inter hU) hfin')
    convert hm using 1
    ext ω
    simp [inter_assoc, Set.encard_eq_zero, Set.nonempty_iff_ne_empty]
  have hleft : MeasurableSet {ω | singletonCellOutput (X ω ∩ B) ∈ Sum.inl '' U} := by
    have heq : {ω | singletonCellOutput (X ω ∩ B) ∈ Sum.inl '' U} =
        {ω | (X ω ∩ B).encard = 1} ∩ {ω | (X ω ∩ B ∩ U).Nonempty} := by
      ext ω
      exact singletonCellOutput_inl_iff _ _
    rw [heq]
    exact hone.inter hocc
  by_cases hr : Sum.inr () ∈ V
  · have heq : (fun ω => singletonCellOutput (X ω ∩ B)) ⁻¹' V =
        {ω | singletonCellOutput (X ω ∩ B) ∈ Sum.inl '' U} ∪
          {ω | (X ω ∩ B).encard ≠ 1} := by
      ext ω
      by_cases h : (X ω ∩ B).encard = 1
      · simp [singletonCellOutput, h, U]
      · simp [singletonCellOutput, h, hr]
    rw [heq]
    exact hleft.union hone.compl
  · have heq : (fun ω => singletonCellOutput (X ω ∩ B)) ⁻¹' V =
        {ω | singletonCellOutput (X ω ∩ B) ∈ Sum.inl '' U} := by
      ext ω
      by_cases h : (X ω ∩ B).encard = 1
      · simp [singletonCellOutput, h, U]
      · simp [singletonCellOutput, h, hr]
    rwa [heq]

end ParetoPeeling.HigherDim
