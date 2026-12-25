import ParetoPeeling.Steps.Sec3.PoissonConfigurationInsertion

/-! # The sink contribution to the Poisson adjoint

The Poisson insertion identity converts removal of the leftmost particle
into insertion at a point strictly to the left of the configuration.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

/-- An independent point from a nonatomic law is almost surely absent. -/
theorem ae_fresh_point (μ : Measure (FinitePointConfiguration ℝ)) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] (hna : ∀ x, ν {x} = 0) :
    ∀ᵐ p ∂(μ.prod ν), p.2 ∉ p.1.points := by
  letI : NullSingletonClass ν := ⟨hna⟩
  have hm : MeasurableSet {p : FinitePointConfiguration ℝ × ℝ | p.2 ∉ p.1.points} :=
    FinitePointConfiguration.measurableSet_mem.compl
  apply (Measure.ae_prod_iff_ae_ae hm).2
  filter_upwards with A
  exact A.points.finite_toSet.countable.ae_notMem ν


/-- A fresh inserted point is leftmost exactly when it lies below all old points. -/
theorem FinitePointConfiguration.first_insertPoint_eq_iff (A : FinitePointConfiguration ℝ) (x : ℝ) (hx : x ∉ A.points) :
    (FinitePointConfiguration.insertPoint (A, x)).first = x ↔
      ∀ y ∈ A.points, x < y := by
  classical
  let S := insert x A.points
  have hs : S.Nonempty := ⟨x, Finset.mem_insert_self _ _⟩
  have hf : (FinitePointConfiguration.insertPoint (A, x)).first = S.min' hs := by
    change (if h : S.Nonempty then S.min' h else 0) = S.min' hs
    simp [hs]
  rw [hf]
  constructor
  · intro heq y hy
    have hle : S.min' hs ≤ y := Finset.min'_le S y (Finset.mem_insert_of_mem hy)
    rw [heq] at hle
    have hne : x ≠ y := fun h => hx (h ▸ hy)
    exact lt_of_le_of_ne hle hne
  · intro hall
    apply le_antisymm (Finset.min'_le S x (Finset.mem_insert_self _ _))
    apply Finset.le_min'
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact le_rfl
    · exact (hall y hy).le


/-- A sink removes a point inserted to the left of the configuration. -/
theorem FinitePointConfiguration.sink_insertPoint_of_first (A : FinitePointConfiguration ℝ) (x : ℝ)
    (hx : ∀ y ∈ A.points, x < y) :
    (FinitePointConfiguration.insertPoint (A, x)).sink = A := by
  classical
  cases A with
  | mk A =>
    change (⟨hammersleySink (insert x A)⟩ : FinitePointConfiguration ℝ) = ⟨A⟩
    rw [hammersleySink_insert_of_first A x hx]


open Classical in
/-- The nonempty sink term is dual to insertion of a new leftmost point. -/
theorem poissonConfigurationLaw_sink_adjoint (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (f : FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hf : Measurable f) (hbound : ∀ A, ‖f A‖ ≤ C) :
    (∫ A : FinitePointConfiguration ℝ, if A.points.Nonempty then f A.sink else 0
      ∂(poissonConfigurationLaw r ν)) =
    (r : ℝ) * ∫ A, ∫ x, if ∀ y ∈ A.points, x < y then f A else 0 ∂ν
      ∂(poissonConfigurationLaw r ν) := by
  classical
  let μ := poissonConfigurationLaw r ν
  haveI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  let Φ : ℝ × FinitePointConfiguration ℝ → ℝ := fun p =>
    if p.2.points.Nonempty ∧ p.2.first = p.1 then f p.2.sink else 0
  have hcond : MeasurableSet {p : ℝ × FinitePointConfiguration ℝ |
      p.2.points.Nonempty ∧ p.2.first = p.1} :=
    (measurable_snd FinitePointConfiguration.measurableSet_nonempty).inter
      (measurableSet_eq_fun (FinitePointConfiguration.measurable_first.comp measurable_snd) measurable_fst)
  have hΦ : Measurable Φ := Measurable.ite hcond
    (hf.comp (FinitePointConfiguration.measurable_sink.comp measurable_snd)) measurable_const
  have hC : 0 ≤ C := (norm_nonneg (f ⟨∅⟩)).trans (hbound ⟨∅⟩)
  have hΦbound : ∀ p, ‖Φ p‖ ≤ C := by
    intro p
    dsimp only [Φ]
    split_ifs
    · exact hbound _
    · simpa using hC
  have h := poissonConfigurationLaw_mecke r ν hna Φ C hΦ hΦbound
  have hsum (A : FinitePointConfiguration ℝ) :
      (∑ x ∈ A.points, Φ (x, A)) = if A.points.Nonempty then f A.sink else 0 := by
    by_cases hA : A.points.Nonempty
    · rw [if_pos hA]
      have hfirst : A.first ∈ A.points := by
        simp [FinitePointConfiguration.first, hA, Finset.min'_mem]
      rw [Finset.sum_eq_single A.first]
      · simp [Φ, hA]
      · intro x hx hne
        simp [Φ, hne.symm]
      · intro hn
        exact (hn hfirst).elim
    · have hempty : A.points = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      simp [hempty]
  simp_rw [hsum] at h
  have hfresh : ∀ᵐ A ∂μ, ∀ᵐ x ∂ν, x ∉ A.points :=
    Measure.ae_ae_of_ae_prod (ae_fresh_point μ ν hna)
  have hins : ∀ᵐ A ∂μ,
      (∫ x, Φ (x, FinitePointConfiguration.insertPoint (A, x)) ∂ν) =
        ∫ x, if ∀ y ∈ A.points, x < y then f A else 0 ∂ν := by
    filter_upwards [hfresh] with A hA
    apply integral_congr_ae
    filter_upwards [hA] with x hx
    have hiff := FinitePointConfiguration.first_insertPoint_eq_iff A x hx
    have hne : (FinitePointConfiguration.insertPoint (A, x)).points.Nonempty := by
      exact ⟨x, Finset.mem_insert_self _ _⟩
    by_cases hs : ∀ y ∈ A.points, x < y
    · dsimp only [Φ, Prod.snd, Prod.fst]
      rw [if_pos ⟨hne, hiff.mpr hs⟩, if_pos hs,
        FinitePointConfiguration.sink_insertPoint_of_first A x hs]
    · have hnot := mt hiff.mp hs
      dsimp only [Φ, Prod.snd, Prod.fst]
      rw [if_neg (fun h => hnot h.2), if_neg hs]
  rw [show (∫ A, ∫ x, Φ (x, FinitePointConfiguration.insertPoint (A, x)) ∂ν ∂μ) =
      (∫ A, ∫ x, if ∀ y ∈ A.points, x < y then f A else 0 ∂ν ∂μ) from integral_congr_ae hins] at h
  exact h

end ParetoPeeling
