import ParetoPeeling.Steps.Sec3.HammersleySinkAdjoint

/-! # The rightmost-point Poisson adjoint

The Poisson insertion identity converts the nonempty-configuration term into
insertion of a point to the right of every existing particle.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

open Classical in
/-- The nonempty term is dual to insertion of a new rightmost point. -/
theorem poissonConfigurationLaw_rightmost_adjoint (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    (∫ A : FinitePointConfiguration ℝ, if A.points.Nonempty then f A else 0
      ∂(poissonConfigurationLaw r ν)) =
    (r : ℝ) * ∫ A, ∫ x, if ∀ y ∈ A.points, y ≤ x then
      f (FinitePointConfiguration.insertPoint (A, x)) else 0 ∂ν
      ∂(poissonConfigurationLaw r ν) := by
  classical
  let Φ : ℝ × FinitePointConfiguration ℝ → ℝ := fun p =>
    if p.1 ∈ p.2.points ∧ ¬ ∃ y ∈ p.2.points, p.1 < y then f p.2 else 0
  have hcond : MeasurableSet {p : ℝ × FinitePointConfiguration ℝ |
      p.1 ∈ p.2.points ∧ ¬ ∃ y ∈ p.2.points, p.1 < y} :=
    (FinitePointConfiguration.measurableSet_mem.preimage measurable_swap).inter
      ((FinitePointConfiguration.measurableSet_exists_right.preimage measurable_swap).compl)
  have hΦ : Measurable Φ := Measurable.ite hcond (hf.comp measurable_snd) measurable_const
  have hC : 0 ≤ C := (norm_nonneg (f ⟨∅⟩)).trans (hbound ⟨∅⟩)
  have hΦbound : ∀ p, ‖Φ p‖ ≤ C := by
    intro p
    dsimp only [Φ]
    split_ifs
    · exact hbound _
    · simpa using hC
  have h := poissonConfigurationLaw_mecke r ν hna Φ C hΦ hΦbound
  have hsum (A : FinitePointConfiguration ℝ) :
      (∑ x ∈ A.points, Φ (x, A)) = if A.points.Nonempty then f A else 0 := by
    by_cases hA : A.points.Nonempty
    · rw [if_pos hA]
      let a := A.points.max' hA
      have ha : a ∈ A.points := Finset.max'_mem A.points hA
      have haMax : ¬ ∃ y ∈ A.points, a < y := by
        rintro ⟨y, hy, hay⟩
        exact (not_lt_of_ge (Finset.le_max' A.points y hy)) hay
      rw [Finset.sum_eq_single a]
      · simp [Φ, ha, haMax]
      · intro x hx hne
        have hxa : x < a := lt_of_le_of_ne (Finset.le_max' A.points x hx) hne
        simp [Φ, hx, show ∃ y ∈ A.points, x < y from ⟨a, ha, hxa⟩]
      · intro hn
        exact (hn ha).elim
    · have hempty : A.points = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      simp [hempty]
  simp_rw [hsum] at h
  have heq (A : FinitePointConfiguration ℝ) (x : ℝ) :
      Φ (x, FinitePointConfiguration.insertPoint (A, x)) =
        if ∀ y ∈ A.points, y ≤ x then f (FinitePointConfiguration.insertPoint (A, x)) else 0 := by
    have hx : x ∈ (FinitePointConfiguration.insertPoint (A, x)).points :=
      Finset.mem_insert_self _ _
    have hiff : (¬ ∃ y ∈ (FinitePointConfiguration.insertPoint (A, x)).points, x < y) ↔
        ∀ y ∈ A.points, y ≤ x := by
      simp [FinitePointConfiguration.insertPoint, not_lt]
    dsimp only [Φ, Prod.fst, Prod.snd]
    simp only [hx, true_and, hiff]
  simp_rw [heq] at h
  exact h

end ParetoPeeling
