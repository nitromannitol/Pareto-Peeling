import ParetoPeeling.Steps.Sec3.FinitePointInsertErase

/-! # Measurability of Hammersley updates

For a finite configuration, the nearest particle to the right of a varying
update location is measurable. The update map is therefore measurable.
-/

open MeasureTheory ProbabilityTheory Set
namespace ParetoPeeling

/-- Having a point in a measurable set is measurable. -/
theorem FinitePointConfiguration.measurableSet_exists_mem {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet {A : FinitePointConfiguration ℝ | ∃ x ∈ A.points, x ∈ B} := by
  have heq : {A : FinitePointConfiguration ℝ | ∃ x ∈ A.points, x ∈ B} =
      {A | A.count B ≠ 0} := by
    ext A
    simp [FinitePointConfiguration.count]
  rw [heq]
  exact ((FinitePointConfiguration.measurable_count hB) (measurableSet_singleton 0)).compl

/-- Having a point between a varying position and a fixed cutoff is measurable. -/
theorem FinitePointConfiguration.measurableSet_exists_between (r : ℝ) : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ |
    ∃ y ∈ p.1.points, p.2 < y ∧ y < r} := by
  have heq : {p : FinitePointConfiguration ℝ × ℝ | ∃ y ∈ p.1.points, p.2 < y ∧ y < r} =
      ⋃ q : ℚ, {p | p.2 < (q : ℝ)} ∩ {p | ∃ y ∈ p.1.points, (q : ℝ) < y ∧ y < r} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨y, hy, hxy, hyr⟩
      obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
      exact ⟨q, hxq, y, hy, hqy, hyr⟩
    · rintro ⟨q, hxq, y, hy, hqy, hyr⟩
      exact ⟨y, hy, hxq.trans hqy, hyr⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.inter (measurableSet_lt measurable_snd measurable_const)
  change MeasurableSet (Prod.fst ⁻¹' {A : FinitePointConfiguration ℝ | ∃ y ∈ A.points, y ∈ Ioo (q : ℝ) r})
  exact measurable_fst (FinitePointConfiguration.measurableSet_exists_mem measurableSet_Ioo)


/-- Having a point to the right of a varying position is measurable. -/
theorem FinitePointConfiguration.measurableSet_exists_right : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ |
    ∃ y ∈ p.1.points, p.2 < y} := by
  have heq : {p : FinitePointConfiguration ℝ × ℝ | ∃ y ∈ p.1.points, p.2 < y} =
      ⋃ n : ℕ, {p | ∃ y ∈ p.1.points, p.2 < y ∧ y < (n : ℝ)} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨n, hyn⟩ := exists_nat_gt y
      exact ⟨n, y, hy, hxy, hyn⟩
    · rintro ⟨n, y, hy, hxy, _⟩
      exact ⟨y, hy, hxy⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n => FinitePointConfiguration.measurableSet_exists_between n


/-- The first point to the right of a position, or zero when there is none. -/
noncomputable def FinitePointConfiguration.successor (p : FinitePointConfiguration ℝ × ℝ) : ℝ := by
  classical
  let R := p.1.points.filter (fun y => p.2 < y)
  exact if h : R.Nonempty then R.min' h else 0

/-- The successor selector is jointly measurable. -/
theorem FinitePointConfiguration.measurable_successor : Measurable (FinitePointConfiguration.successor : FinitePointConfiguration ℝ × ℝ → ℝ) := by
  classical
  apply measurable_of_Iio
  intro r
  have heq : (FinitePointConfiguration.successor : FinitePointConfiguration ℝ × ℝ → ℝ) ⁻¹' Iio r =
      {p | ∃ y ∈ p.1.points, p.2 < y ∧ y < r} ∪
      {p | (¬ ∃ y ∈ p.1.points, p.2 < y) ∧ 0 < r} := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq]
    let R := p.1.points.filter (fun y => p.2 < y)
    have hr : R.Nonempty ↔ ∃ y ∈ p.1.points, p.2 < y := by
      simp [R, Finset.Nonempty]
    by_cases hR : R.Nonempty
    · have he : ∃ y ∈ p.1.points, p.2 < y := hr.mp hR
      change (if h : R.Nonempty then R.min' h else 0) < r ↔ _
      simp only [dif_pos hR, he, not_true_eq_false, false_and, or_false]
      constructor
      · intro h
        have hm := Finset.mem_filter.mp (Finset.min'_mem R hR)
        exact ⟨_, hm.1, hm.2, h⟩
      · rintro ⟨y, hy, hxy, hyr⟩
        exact lt_of_le_of_lt (Finset.min'_le R y (Finset.mem_filter.mpr ⟨hy, hxy⟩)) hyr
    · have he : ¬ ∃ y ∈ p.1.points, p.2 < y := mt hr.mpr hR
      change (if h : R.Nonempty then R.min' h else 0) < r ↔ _
      rw [dif_neg hR]
      constructor
      · intro h
        exact Or.inr ⟨he, h⟩
      · rintro (⟨y, hy, hxy, _⟩ | ⟨_, h⟩)
        · exact (he ⟨y, hy, hxy⟩).elim
        · exact h
  rw [heq]
  apply MeasurableSet.union (FinitePointConfiguration.measurableSet_exists_between r)
  have hc : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ | 0 < r} := by
    by_cases hr : 0 < r <;> simp [hr]
  exact FinitePointConfiguration.measurableSet_exists_right.compl.inter hc


/-- Apply one Hammersley update to a finite configuration. -/
noncomputable def FinitePointConfiguration.update (p : FinitePointConfiguration ℝ × ℝ) :
    FinitePointConfiguration ℝ := ⟨hammersleyUpdate p.1.points p.2⟩

open Classical in
/-- An update removes the successor if present, then inserts the update point. -/
theorem FinitePointConfiguration.update_eq (p : FinitePointConfiguration ℝ × ℝ) :
    FinitePointConfiguration.update p =
      if ∃ y ∈ p.1.points, p.2 < y then
        FinitePointConfiguration.insertPoint
          (FinitePointConfiguration.erasePoint (p.1, FinitePointConfiguration.successor p), p.2)
      else FinitePointConfiguration.insertPoint p := by
  classical
  let R := p.1.points.filter (fun y => p.2 < y)
  have hr : R.Nonempty ↔ ∃ y ∈ p.1.points, p.2 < y := by
    simp [R, Finset.Nonempty]
  by_cases hR : R.Nonempty
  · have he := hr.mp hR
    simp only [if_pos he]
    change (⟨if h : R.Nonempty then insert p.2 (p.1.points.erase (R.min' h))
      else insert p.2 p.1.points⟩ : FinitePointConfiguration ℝ) = _
    simp [hR, FinitePointConfiguration.insertPoint, FinitePointConfiguration.erasePoint,
      FinitePointConfiguration.successor, R]
  · have he : ¬ ∃ y ∈ p.1.points, p.2 < y := mt hr.mpr hR
    simp only [if_neg he]
    change (⟨if h : R.Nonempty then insert p.2 (p.1.points.erase (R.min' h))
      else insert p.2 p.1.points⟩ : FinitePointConfiguration ℝ) = _
    simp [hR, FinitePointConfiguration.insertPoint]

/-- Hammersley updates are jointly measurable in the configuration and position. -/
theorem FinitePointConfiguration.measurable_update : Measurable (FinitePointConfiguration.update :
    FinitePointConfiguration ℝ × ℝ → FinitePointConfiguration ℝ) := by
  classical
  have hleft : Measurable (fun p : FinitePointConfiguration ℝ × ℝ =>
      FinitePointConfiguration.insertPoint
        (FinitePointConfiguration.erasePoint (p.1, FinitePointConfiguration.successor p), p.2)) := by
    have herase : Measurable (fun p : FinitePointConfiguration ℝ × ℝ =>
        FinitePointConfiguration.erasePoint (p.1, FinitePointConfiguration.successor p)) :=
      FinitePointConfiguration.measurable_erasePoint.comp
        (measurable_fst.prodMk FinitePointConfiguration.measurable_successor)
    exact FinitePointConfiguration.measurable_insertPoint.comp (herase.prodMk measurable_snd)
  have h : Measurable (fun p : FinitePointConfiguration ℝ × ℝ =>
      if ∃ y ∈ p.1.points, p.2 < y then
        FinitePointConfiguration.insertPoint
          (FinitePointConfiguration.erasePoint (p.1, FinitePointConfiguration.successor p), p.2)
      else FinitePointConfiguration.insertPoint p) :=
    Measurable.ite FinitePointConfiguration.measurableSet_exists_right hleft
      FinitePointConfiguration.measurable_insertPoint
  convert h using 1
  ext p
  exact FinitePointConfiguration.update_eq p

end ParetoPeeling
