import ParetoPeeling.Steps.Sec3.FinitePointConfiguration
import ParetoPeeling.Steps.Sec3.HammersleySink

/-! # Measurability of the boundary sink

The leftmost point of a finite configuration is measurable in the counting
structure, as is the operation that removes it.
-/

open MeasureTheory ProbabilityTheory Set
namespace ParetoPeeling

/-- The leftmost point, or zero for the empty configuration. -/
noncomputable def FinitePointConfiguration.first (A : FinitePointConfiguration ℝ) : ℝ := by
  classical
  exact if h : A.points.Nonempty then A.points.min' h else 0

/-- Nonempty finite configurations form a measurable set. -/
theorem FinitePointConfiguration.measurableSet_nonempty : MeasurableSet {A : FinitePointConfiguration ℝ | A.points.Nonempty} := by
  have heq : {A : FinitePointConfiguration ℝ | A.points.Nonempty} =
      {A | A.count Set.univ ≠ 0} := by
    ext A
    simp [FinitePointConfiguration.count, Finset.nonempty_iff_ne_empty]
  rw [heq]
  exact ((FinitePointConfiguration.measurable_count MeasurableSet.univ)
    (measurableSet_singleton 0)).compl

/-- Having a point below a given cutoff is measurable. -/
theorem FinitePointConfiguration.measurableSet_exists_lt (r : ℝ) : MeasurableSet {A : FinitePointConfiguration ℝ | ∃ x ∈ A.points, x < r} := by
  have heq : {A : FinitePointConfiguration ℝ | ∃ x ∈ A.points, x < r} =
      {A | A.count (Iio r) ≠ 0} := by
    ext A
    simp [FinitePointConfiguration.count]
  rw [heq]
  exact ((FinitePointConfiguration.measurable_count measurableSet_Iio)
    (measurableSet_singleton 0)).compl


/-- The leftmost-point selector is measurable. -/
theorem FinitePointConfiguration.measurable_first : Measurable (FinitePointConfiguration.first : FinitePointConfiguration ℝ → ℝ) := by
  classical
  apply measurable_of_Iio
  intro r
  have heq : (FinitePointConfiguration.first : FinitePointConfiguration ℝ → ℝ) ⁻¹' Iio r =
      {A | ∃ x ∈ A.points, x < r} ∪ {A | ¬ A.points.Nonempty ∧ 0 < r} := by
    ext A
    simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq]
    by_cases hA : A.points.Nonempty
    · simp only [FinitePointConfiguration.first, hA, not_true_eq_false,
        false_and, or_false]
      constructor
      · intro h
        exact ⟨_, Finset.min'_mem A.points hA, h⟩
      · rintro ⟨x, hx, hxr⟩
        exact lt_of_le_of_lt (Finset.min'_le A.points x hx) hxr
    · have hempty : A.points = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      simp [FinitePointConfiguration.first, hempty]
  rw [heq]
  apply MeasurableSet.union (FinitePointConfiguration.measurableSet_exists_lt r)
  have hconst : MeasurableSet {A : FinitePointConfiguration ℝ | 0 < r} := by
    by_cases hr : 0 < r <;> simp [hr]
  exact FinitePointConfiguration.measurableSet_nonempty.compl.inter hconst


/-- Remove the leftmost point, leaving the empty configuration unchanged. -/
noncomputable def FinitePointConfiguration.sink (A : FinitePointConfiguration ℝ) :
    FinitePointConfiguration ℝ := ⟨hammersleySink A.points⟩

open Classical in
/-- A sink decreases a set count when it removes a point of that set. -/
theorem FinitePointConfiguration.count_sink (A : FinitePointConfiguration ℝ) (B : Set ℝ) :
    (FinitePointConfiguration.sink A).count B = A.count B -
      if A.points.Nonempty ∧ A.first ∈ B then 1 else 0 := by
  classical
  by_cases hA : A.points.Nonempty
  · have ha := Finset.min'_mem A.points hA
    by_cases hB : A.points.min' hA ∈ B
    · simp [FinitePointConfiguration.sink, FinitePointConfiguration.count,
        hammersleySink, hA, hB, ha, FinitePointConfiguration.first, Finset.filter_erase]
    · simp [FinitePointConfiguration.sink, FinitePointConfiguration.count,
        hammersleySink, hA, hB, ha, FinitePointConfiguration.first, Finset.filter_erase]
  · have hempty : A.points = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [FinitePointConfiguration.sink, FinitePointConfiguration.count,
      hammersleySink, hempty]


/-- The boundary sink is a measurable configuration map. -/
theorem FinitePointConfiguration.measurable_sink : Measurable (FinitePointConfiguration.sink : FinitePointConfiguration ℝ → FinitePointConfiguration ℝ) := by
  classical
  rw [FinitePointConfiguration.measurable_iff]
  intro B hB
  have hcond : MeasurableSet {A : FinitePointConfiguration ℝ | A.points.Nonempty ∧ A.first ∈ B} :=
    FinitePointConfiguration.measurableSet_nonempty.inter (FinitePointConfiguration.measurable_first hB)
  have hind : Measurable (fun A : FinitePointConfiguration ℝ =>
      if A.points.Nonempty ∧ A.first ∈ B then (1 : ℕ) else 0) :=
    Measurable.ite hcond measurable_const measurable_const
  have hcount := (FinitePointConfiguration.measurable_count hB).sub hind
  convert hcount using 1
  ext A
  exact FinitePointConfiguration.count_sink A B

end ParetoPeeling
