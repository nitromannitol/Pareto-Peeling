import ParetoPeeling.Steps.Sec3.FinitePointMembership

/-! # Measurable point insertion and removal

Inserting or removing a varying point is measurable for the counting
structure on finite configurations.
-/

open MeasureTheory ProbabilityTheory Set
namespace ParetoPeeling

/-- Insert a point into a finite configuration. -/
noncomputable def FinitePointConfiguration.insertPoint (p : FinitePointConfiguration ℝ × ℝ) :
    FinitePointConfiguration ℝ := by
  classical
  exact ⟨insert p.2 p.1.points⟩

/-- Remove a point from a finite configuration. -/
noncomputable def FinitePointConfiguration.erasePoint (p : FinitePointConfiguration ℝ × ℝ) :
    FinitePointConfiguration ℝ := by
  classical
  exact ⟨p.1.points.erase p.2⟩

open Classical in
/-- Insertion adds one to the count exactly when the point is new and in the set. -/
theorem FinitePointConfiguration.count_insertPoint (p : FinitePointConfiguration ℝ × ℝ) (B : Set ℝ) :
    (FinitePointConfiguration.insertPoint p).count B = p.1.count B +
      if p.2 ∈ B ∧ p.2 ∉ p.1.points then 1 else 0 := by
  classical
  by_cases hB : p.2 ∈ B
  · by_cases hx : p.2 ∈ p.1.points
    · have hi : insert p.2 p.1.points = p.1.points := Finset.insert_eq_of_mem hx
      simp [FinitePointConfiguration.insertPoint, FinitePointConfiguration.count, hi, hx]
    · have hxf : p.2 ∉ p.1.points.filter (fun x => x ∈ B) := by simp [hx]
      simp [FinitePointConfiguration.insertPoint, FinitePointConfiguration.count, Finset.filter_insert,
        hB, hx, hxf]
  · simp [FinitePointConfiguration.insertPoint, FinitePointConfiguration.count, Finset.filter_insert, hB]

open Classical in
/-- Removal subtracts one from the count exactly when the point is present and in the set. -/
theorem FinitePointConfiguration.count_erasePoint (p : FinitePointConfiguration ℝ × ℝ) (B : Set ℝ) :
    (FinitePointConfiguration.erasePoint p).count B = p.1.count B -
      if p.2 ∈ B ∧ p.2 ∈ p.1.points then 1 else 0 := by
  classical
  by_cases hB : p.2 ∈ B
  · by_cases hx : p.2 ∈ p.1.points
    · simp [FinitePointConfiguration.erasePoint, FinitePointConfiguration.count, Finset.filter_erase,
        hB, hx]
    · simp [FinitePointConfiguration.erasePoint, FinitePointConfiguration.count, hB, hx]
  · simp [FinitePointConfiguration.erasePoint, FinitePointConfiguration.count, Finset.filter_erase, hB]


/-- Point insertion is jointly measurable. -/
theorem FinitePointConfiguration.measurable_insertPoint : Measurable (FinitePointConfiguration.insertPoint :
    FinitePointConfiguration ℝ × ℝ → FinitePointConfiguration ℝ) := by
  classical
  rw [FinitePointConfiguration.measurable_iff]
  intro B hB
  have hcond : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ |
      p.2 ∈ B ∧ p.2 ∉ p.1.points} :=
    (measurable_snd hB).inter FinitePointConfiguration.measurableSet_mem.compl
  have hind : Measurable (fun p : FinitePointConfiguration ℝ × ℝ =>
      if p.2 ∈ B ∧ p.2 ∉ p.1.points then (1 : ℕ) else 0) :=
    Measurable.ite hcond measurable_const measurable_const
  have hc := ((FinitePointConfiguration.measurable_count hB).comp measurable_fst).add hind
  convert hc using 1
  ext p
  exact FinitePointConfiguration.count_insertPoint p B

/-- Point removal is jointly measurable. -/
theorem FinitePointConfiguration.measurable_erasePoint : Measurable (FinitePointConfiguration.erasePoint :
    FinitePointConfiguration ℝ × ℝ → FinitePointConfiguration ℝ) := by
  classical
  rw [FinitePointConfiguration.measurable_iff]
  intro B hB
  have hcond : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ |
      p.2 ∈ B ∧ p.2 ∈ p.1.points} :=
    (measurable_snd hB).inter FinitePointConfiguration.measurableSet_mem
  have hind : Measurable (fun p : FinitePointConfiguration ℝ × ℝ =>
      if p.2 ∈ B ∧ p.2 ∈ p.1.points then (1 : ℕ) else 0) :=
    Measurable.ite hcond measurable_const measurable_const
  have hc := ((FinitePointConfiguration.measurable_count hB).comp measurable_fst).sub hind
  convert hc using 1
  ext p
  exact FinitePointConfiguration.count_erasePoint p B

end ParetoPeeling
