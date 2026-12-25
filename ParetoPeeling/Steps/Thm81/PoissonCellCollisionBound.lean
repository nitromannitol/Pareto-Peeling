import ParetoPeeling.Steps.Thm81.PoissonCollisions

/-! Probability that a finite family of Poisson cells contains a collision. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- The probability that at least one cell contains two or more points is at
most the sum of the squares of their intensity masses. No independence of
cell counts is needed. -/
theorem poisson_real_some_cell_count_ge_two_le {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (C : ι → Set (Space d))
    (hC : ∀ i, MeasurableSet (C i)) (hfin : ∀ i, μ (C i) < ∞) :
    P.real {ω | ∃ i, 2 ≤ (X ω ∩ C i).encard} ≤
      ∑ i, (μ (C i)).toReal ^ 2 := by
  classical
  let E : ι → Set Ω := fun i => {ω | 2 ≤ (X ω ∩ C i).encard}
  have heq : {ω | ∃ i, 2 ≤ (X ω ∩ C i).encard} = ⋃ i, E i := by
    ext ω
    simp [E]
  rw [heq]
  exact (measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum fun i _ =>
    poisson_real_count_ge_two_le hX (C i) (hC i) (hfin i))

/-- A uniform upper bound on cell mass turns the quadratic collision estimate
into the mesh size times the sum of cell masses. -/
theorem poisson_real_some_cell_count_ge_two_le_mesh {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (C : ι → Set (Space d))
    (hC : ∀ i, MeasurableSet (C i)) (hfin : ∀ i, μ (C i) < ∞)
    (ε : ℝ) (hε : ∀ i, (μ (C i)).toReal ≤ ε) :
    P.real {ω | ∃ i, 2 ≤ (X ω ∩ C i).encard} ≤
      ε * ∑ i, (μ (C i)).toReal := by
  classical
  refine (poisson_real_some_cell_count_ge_two_le hX C hC hfin).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hnonneg : 0 ≤ (μ (C i)).toReal := ENNReal.toReal_nonneg
  nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr (hε i))]

end ParetoPeeling.HigherDim
