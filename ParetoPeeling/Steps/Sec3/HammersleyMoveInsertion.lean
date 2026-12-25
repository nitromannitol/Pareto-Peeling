import ParetoPeeling.Steps.Sec3.HammersleyBirthAdjoint

/-! # The interior update under Poisson insertion

For a fixed update location, the expected contribution of a moved particle
can be rewritten using insertion of its former position.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

/-- The successor is the first configuration point to the right. -/
theorem FinitePointConfiguration.successor_eq_iff (A : FinitePointConfiguration ℝ) (x y : ℝ) :
    ((∃ z ∈ A.points, x < z) ∧ FinitePointConfiguration.successor (A, x) = y) ↔
      y ∈ A.points ∧ x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z := by
  classical
  let R := A.points.filter (fun z => x < z)
  have hr : R.Nonempty ↔ ∃ z ∈ A.points, x < z := by simp [R, Finset.Nonempty]
  by_cases hR : R.Nonempty
  · have he := hr.mp hR
    have hsucc : FinitePointConfiguration.successor (A, x) = R.min' hR := by
      change (if h : R.Nonempty then R.min' h else 0) = R.min' hR
      simp [hR]
    simp only [he, true_and, hsucc]
    constructor
    · intro hy
      have hm := Finset.mem_filter.mp (Finset.min'_mem R hR)
      refine ⟨hy ▸ hm.1, hy ▸ hm.2, ?_⟩
      intro z hz hxz
      have := Finset.min'_le R z (Finset.mem_filter.mpr ⟨hz, hxz⟩)
      simpa only [hy] using this
    · rintro ⟨hy, hxy, hfirst⟩
      apply le_antisymm
      · exact Finset.min'_le R y (Finset.mem_filter.mpr ⟨hy, hxy⟩)
      · apply Finset.le_min'
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact hfirst z hz'.1 hz'.2
  · have he : ¬ ∃ z ∈ A.points, x < z := mt hr.mpr hR
    simp only [he, false_and, false_iff]
    rintro ⟨hy, hxy, _⟩
    exact he ⟨y, hy, hxy⟩

/-- Characterize when an inserted point is the successor of an update. -/
theorem FinitePointConfiguration.successor_insert_eq_iff (A : FinitePointConfiguration ℝ) (x y : ℝ) :
    ((∃ z ∈ (FinitePointConfiguration.insertPoint (A, y)).points, x < z) ∧
      FinitePointConfiguration.successor (FinitePointConfiguration.insertPoint (A, y), x) = y) ↔
      x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z := by
  rw [FinitePointConfiguration.successor_eq_iff]
  simp only [FinitePointConfiguration.insertPoint, Finset.mem_insert, true_or, true_and]
  constructor
  · rintro ⟨hxy, hfirst⟩
    refine ⟨hxy, ?_⟩
    intro z hz hxz
    exact hfirst z (Or.inr hz) hxz
  · rintro ⟨hxy, hfirst⟩
    refine ⟨hxy, ?_⟩
    intro z hz hxz
    rcases hz with rfl | hz
    · exact le_rfl
    · exact hfirst z hz hxz


/-- An update moves a newly inserted successor to the update point. -/
theorem FinitePointConfiguration.update_insertPoint_of_first (A : FinitePointConfiguration ℝ) (x y : ℝ) (hy : y ∉ A.points)
    (hxy : x < y) (hfirst : ∀ z ∈ A.points, x < z → y ≤ z) :
    FinitePointConfiguration.update (FinitePointConfiguration.insertPoint (A, y), x) =
      FinitePointConfiguration.insertPoint (A, x) := by
  classical
  cases A with
  | mk A =>
    change (⟨hammersleyUpdate (insert y A) x⟩ : FinitePointConfiguration ℝ) = ⟨insert x A⟩
    rw [hammersleyUpdate_insert_first A x y hy hxy hfirst]


open Classical in
/-- The expected moved-particle term is expressed by Poisson insertion. -/
theorem poissonConfigurationLaw_update_move_insertion (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ y, ν {y} = 0) (f : FinitePointConfiguration ℝ → ℝ) (C x : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    (∫ A : FinitePointConfiguration ℝ, if ∃ z ∈ A.points, x < z then
      f (FinitePointConfiguration.update (A, x)) else 0 ∂(poissonConfigurationLaw r ν)) =
    (r : ℝ) * ∫ A, ∫ y, if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then
      f (FinitePointConfiguration.insertPoint (A, x)) else 0 ∂ν
      ∂(poissonConfigurationLaw r ν) := by
  classical
  let μ := poissonConfigurationLaw r ν
  haveI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  let T : ℝ × FinitePointConfiguration ℝ → FinitePointConfiguration ℝ × ℝ := fun p => (p.2, x)
  have hT : Measurable T := measurable_snd.prodMk measurable_const
  let Φ : ℝ × FinitePointConfiguration ℝ → ℝ := fun p =>
    if (∃ z ∈ p.2.points, x < z) ∧ FinitePointConfiguration.successor (p.2, x) = p.1 then
      f (FinitePointConfiguration.update (p.2, x)) else 0
  have hc : MeasurableSet {p : ℝ × FinitePointConfiguration ℝ |
      (∃ z ∈ p.2.points, x < z) ∧ FinitePointConfiguration.successor (p.2, x) = p.1} :=
    (hT FinitePointConfiguration.measurableSet_exists_right).inter
      (measurableSet_eq_fun (FinitePointConfiguration.measurable_successor.comp hT) measurable_fst)
  have hΦ : Measurable Φ := Measurable.ite hc
    (hf.comp (FinitePointConfiguration.measurable_update.comp hT)) measurable_const
  have hC : 0 ≤ C := (norm_nonneg (f ⟨∅⟩)).trans (hbound ⟨∅⟩)
  have hΦbound : ∀ p, ‖Φ p‖ ≤ C := by
    intro p
    dsimp only [Φ]
    split_ifs
    · exact hbound _
    · simpa using hC
  have h := poissonConfigurationLaw_mecke r ν hna Φ C hΦ hΦbound
  have hsum (A : FinitePointConfiguration ℝ) :
      (∑ y ∈ A.points, Φ (y, A)) = if ∃ z ∈ A.points, x < z then
        f (FinitePointConfiguration.update (A, x)) else 0 := by
    by_cases he : ∃ z ∈ A.points, x < z
    · rw [if_pos he]
      let y := FinitePointConfiguration.successor (A, x)
      have hy : y ∈ A.points :=
        ((FinitePointConfiguration.successor_eq_iff A x y).mp ⟨he, rfl⟩).1
      rw [Finset.sum_eq_single y]
      · simp [Φ, he, y]
      · intro z hz hne
        dsimp only [Φ, Prod.snd, Prod.fst]
        rw [if_neg (fun h => hne h.2.symm)]
      · intro hn
        exact (hn hy).elim
    · simp [Φ, he]
  simp_rw [hsum] at h
  have hfresh : ∀ᵐ A ∂μ, ∀ᵐ y ∂ν, y ∉ A.points :=
    Measure.ae_ae_of_ae_prod (ae_fresh_point μ ν hna)
  have hins : ∀ᵐ A ∂μ,
      (∫ y, Φ (y, FinitePointConfiguration.insertPoint (A, y)) ∂ν) =
        ∫ y, if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then
          f (FinitePointConfiguration.insertPoint (A, x)) else 0 ∂ν := by
    filter_upwards [hfresh] with A hA
    apply integral_congr_ae
    filter_upwards [hA] with y hy
    have hiff := FinitePointConfiguration.successor_insert_eq_iff A x y
    by_cases hs : x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z
    · dsimp only [Φ, Prod.snd, Prod.fst]
      rw [if_pos (hiff.mpr hs), if_pos hs,
        FinitePointConfiguration.update_insertPoint_of_first A x y hy hs.1 hs.2]
    · dsimp only [Φ, Prod.snd, Prod.fst]
      rw [if_neg (mt hiff.mp hs), if_neg hs]
  rw [show (∫ A, ∫ y, Φ (y, FinitePointConfiguration.insertPoint (A, y)) ∂ν ∂μ) =
      (∫ A, ∫ y, if x < y ∧ ∀ z ∈ A.points, x < z → y ≤ z then
        f (FinitePointConfiguration.insertPoint (A, x)) else 0 ∂ν ∂μ) from integral_congr_ae hins] at h
  exact h

end ParetoPeeling
