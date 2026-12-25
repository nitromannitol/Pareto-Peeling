import ParetoPeeling.Steps.Thm81.PoissonCollisions

/-! Occupancy bounds for disjoint Poisson cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ParetoPeeling.HigherDim

/-- A Poisson random variable is nonzero with probability at most its mean. -/
theorem poissonMeasure_real_nonzero_le (r : ℝ≥0) :
    (poissonMeasure r).real {n : ℕ | n ≠ 0} ≤ (r : ℝ) := by
  have hsum := measureReal_add_measureReal_compl (μ := poissonMeasure r)
    (show MeasurableSet ({0} : Set ℕ) from MeasurableSet.of_discrete)
  have hz : (poissonMeasure r).real {0} = Real.exp (-(r : ℝ)) := by
    rw [poissonMeasure_real_singleton]
    simp
  have hcomp : ({0} : Set ℕ)ᶜ = {n : ℕ | n ≠ 0} := by ext n; simp
  rw [hcomp, hz, probReal_univ] at hsum
  have hexp : 1 - (r : ℝ) ≤ Real.exp (-(r : ℝ)) := by
    linarith [Real.add_one_le_exp (-(r : ℝ))]
  linarith

/-- The probability that a Poisson cell is occupied is at most its intensity. -/
theorem poisson_real_cell_occupied_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : Set (Space d))
    (hB : MeasurableSet B) (hfin : μ B < ∞) :
    P.real {ω | (X ω ∩ B).Nonempty} ≤ (μ B).toReal := by
  have hlaw := (hX.hasLaw_encard_inter B hB hfin).measure_eq
    (p := fun n : ℕ∞ => n ≠ 0) (MeasurableSet.of_discrete)
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at hlaw
  have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {n | n ≠ 0} = {n : ℕ | n ≠ 0} := by
    ext n
    simp
  rw [hpre] at hlaw
  have heq : P.real {ω | (X ω ∩ B).Nonempty} =
      (poissonMeasure (μ B).toNNReal).real {n : ℕ | n ≠ 0} := by
    apply congrArg ENNReal.toReal
    simpa only [Set.encard_ne_zero] using hlaw
  rw [heq]
  simpa only [ENNReal.coe_toNNReal_eq_toReal] using
    poissonMeasure_real_nonzero_le (μ B).toNNReal

/-- Independent disjoint Poisson cells are jointly occupied with probability
at most the product of their intensities. -/
theorem poisson_real_disjoint_cells_occupied_le {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : Fin n → Set (Space d))
    (hB : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, μ (B i) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    P.real {ω | ∀ i, (X ω ∩ B i).Nonempty} ≤ ∏ i, (μ (B i)).toReal := by
  classical
  have hi := (hX.iIndepFun_encard_inter n B hB hfin hdisj).measure_inter_preimage_eq_mul
    Finset.univ (sets := fun _ => ({0} : Set ℕ∞)ᶜ)
    (fun _ _ => measurableSet_singleton 0 |>.compl)
  have hf (i : Fin n) : (fun ω => (X ω ∩ B i).encard) ⁻¹' ({0} : Set ℕ∞)ᶜ =
      {ω | (X ω ∩ B i).Nonempty} := by
    ext ω
    simp [Set.nonempty_iff_ne_empty]
  simp only [hf] at hi
  have heq : P {ω | ∀ i, (X ω ∩ B i).Nonempty} =
      ∏ i, P {ω | (X ω ∩ B i).Nonempty} := by
    simpa only [Finset.mem_univ, iInter_true, Finset.prod_const_one, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.encard_ne_zero, Set.preimage_setOf_eq, Set.setOf_forall]
      using hi
  rw [measureReal_def, heq, ENNReal.toReal_prod]
  apply Finset.prod_le_prod
  · intro i hi
    exact measureReal_nonneg
  · intro i hi
    exact poisson_real_cell_occupied_le hX (B i) (hB i) (hfin i)

end ParetoPeeling.HigherDim
