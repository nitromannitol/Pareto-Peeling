import ParetoPeeling.Steps.Thm81.PoissonCellSelector

/-! Count representations of singleton-cell selector events. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The event that the singleton selector chooses a point in a set is described
by the counts in the two disjoint pieces of the cell. -/
theorem singletonCellOutput_inl_iff_split_counts {β : Type*} (A U : Set β) :
    singletonCellOutput A ∈ Sum.inl '' U ↔
      (A ∩ U).encard = 1 ∧ (A \ U).encard = 0 := by
  rw [singletonCellOutput_inl_iff]
  constructor
  · rintro ⟨hA, ⟨x, hxA, hxU⟩⟩
    obtain ⟨y, hy⟩ := Set.encard_eq_one.mp hA
    have hxy : x = y := by simpa [hy] using hxA
    subst y
    have hd : ({x} : Set β) \ U = ∅ := by
      ext z
      simp only [mem_sdiff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hz⟩
      exact hz hxU
    simp [hy, hxU, hd]
  · rintro ⟨h₁, h₀⟩
    have hsum := Set.encard_sdiff_add_encard_inter A U
    have hA : A.encard = 1 := by simpa [h₀, h₁] using hsum.symm
    have hne : (A ∩ U).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro h
      simp [h] at h₁
    exact ⟨hA, hne⟩

/-- If the empty-trial marker lies in the test set, its complement is described
by singleton selection in the complementary point test set. -/
theorem singletonCellOutput_mem_iff_not_split_counts {β : Type*}
    (A : Set β) (V : Set (β ⊕ Unit)) (hV : Sum.inr () ∈ V) :
    singletonCellOutput A ∈ V ↔
      ¬ ((A ∩ (Sum.inl ⁻¹' V)ᶜ).encard = 1 ∧
          (A \ (Sum.inl ⁻¹' V)ᶜ).encard = 0) := by
  rw [← singletonCellOutput_inl_iff_split_counts]
  classical
  by_cases h : A.encard = 1
  · simp [singletonCellOutput, h]
  · simp [singletonCellOutput, h, hV]

end ParetoPeeling.HigherDim
