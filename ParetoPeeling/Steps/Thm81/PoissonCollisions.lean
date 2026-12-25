import ParetoPeeling.Steps.Thm81.OpenLaw

/-! Quadratic small-cell bounds for Poisson point counts. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ParetoPeeling.HigherDim

/-- A Poisson random variable has probability at most the square of its
mean of taking a value at least two. -/
theorem poissonMeasure_real_ge_two_le (r : ℝ≥0) :
    (poissonMeasure r).real {n : ℕ | 2 ≤ n} ≤ (r : ℝ) ^ 2 := by
  let S : Set ℕ := {0} ∪ {1}
  have hcomp : Sᶜ = {n : ℕ | 2 ≤ n} := by
    ext n
    simp only [S, mem_compl_iff, mem_union, mem_singleton_iff, mem_setOf_eq]
    omega
  have hunion : (poissonMeasure r).real S =
      Real.exp (-(r : ℝ)) + Real.exp (-(r : ℝ)) * r := by
    rw [show S = ({0} : Set ℕ) ∪ {1} from rfl,
      measureReal_union (by simp) (measurableSet_singleton 1),
      poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    simp
  have hsum := measureReal_add_measureReal_compl (μ := poissonMeasure r)
    (show MeasurableSet S from MeasurableSet.of_discrete)
  rw [hcomp, hunion, probReal_univ] at hsum
  have hexp : 1 - (r : ℝ) ≤ Real.exp (-(r : ℝ)) := by
    linarith [Real.add_one_le_exp (-(r : ℝ))]
  have hr : 0 ≤ (r : ℝ) := r.coe_nonneg
  have hm := mul_le_mul_of_nonneg_right hexp hr
  nlinarith

/-- The probability of two or more Poisson points in a finite-intensity
cell is bounded by the square of the cell intensity. -/
theorem poisson_real_count_ge_two_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : Set (Space d))
    (hB : MeasurableSet B) (hfin : μ B < ∞) :
    P.real {ω | 2 ≤ (X ω ∩ B).encard} ≤ (μ B).toReal ^ 2 := by
  have hlaw := (hX.hasLaw_encard_inter B hB hfin).measure_eq
    (p := fun n : ℕ∞ => 2 ≤ n) (MeasurableSet.of_discrete)
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at hlaw
  have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {n | 2 ≤ n} = {n : ℕ | 2 ≤ n} := by
    ext n
    simp only [mem_preimage, mem_setOf_eq]
    exact_mod_cast (Iff.rfl : 2 ≤ n ↔ 2 ≤ n)
  rw [hpre] at hlaw
  have heq : P.real {ω | 2 ≤ (X ω ∩ B).encard} =
      (poissonMeasure (μ B).toNNReal).real {n : ℕ | 2 ≤ n} := by
    apply congrArg ENNReal.toReal
    exact hlaw
  rw [heq]
  simpa only [ENNReal.coe_toNNReal_eq_toReal] using poissonMeasure_real_ge_two_le (μ B).toNNReal

/-- Fine finite cell covers with vanishing squared intensity exclude ties of
a projection on a Poisson cloud almost surely. -/
theorem poisson_ae_projection_injective_of_cell_covers {d : ℕ} {Ω α : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : Set (Space d)) (f : Space d → α)
    (m : ℕ → ℕ) (C : ∀ n, Fin (m n) → Set (Space d))
    (hC : ∀ n i, MeasurableSet (C n i)) (hfin : ∀ n i, μ (C n i) < ∞)
    (hcover : ∀ n, ∀ x ∈ B, ∀ y ∈ B, f x = f y →
      ∃ i, x ∈ C n i ∧ y ∈ C n i)
    (hsmall : Tendsto (fun n => ∑ i, (μ (C n i)).toReal ^ 2) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Set.InjOn f (X ω ∩ B) := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm ?_ measureReal_nonneg
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hsmall
  filter_upwards [] with n
  let E : Fin (m n) → Set Ω := fun i => {ω | 2 ≤ (X ω ∩ C n i).encard}
  have hsub : {ω | ¬ Set.InjOn f (X ω ∩ B)} ⊆ ⋃ i, E i := by
    intro ω hω
    simp only [Set.InjOn, not_forall] at hω
    obtain ⟨x, hx, y, hy, heq, hne⟩ := hω
    obtain ⟨i, hxi, hyi⟩ := hcover n x hx.2 y hy.2 heq
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change 2 ≤ (X ω ∩ C n i).encard
    rw [← Set.encard_pair hne]
    apply Set.encard_le_encard
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, mem_inter_iff]
    exact ⟨⟨hx.1, hxi⟩, ⟨hy.1, hyi⟩⟩
  calc
    _ ≤ P.real (⋃ i, E i) := measureReal_mono hsub
    _ ≤ ∑ i, P.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ i, (μ (C n i)).toReal ^ 2 := Finset.sum_le_sum fun i _ =>
      poisson_real_count_ge_two_le hX (C n i) (hC n i) (hfin n i)

end ParetoPeeling.HigherDim
