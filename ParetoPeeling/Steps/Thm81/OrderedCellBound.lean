import ParetoPeeling.Steps.Thm81.PoissonOccupancyBound

/-! A union bound for candidate chains of disjoint Poisson cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- If an event requires at least one of finitely many candidate families
of disjoint cells to be fully occupied, its probability is bounded by the
sum of their intensity products. -/
theorem poisson_real_candidate_cells_le {d r : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : ι → Fin r → Set (Space d))
    (hB : ∀ a i, MeasurableSet (B a i)) (hfin : ∀ a i, μ (B a i) < ∞)
    (hdisj : ∀ a, Pairwise (Function.onFun Disjoint (B a)))
    (E : Set Ω) (hE : E ⊆ {ω | ∃ a, ∀ i, (X ω ∩ B a i).Nonempty}) :
    P.real E ≤ ∑ a, ∏ i, (μ (B a i)).toReal := by
  let C : ι → Set Ω := fun a => {ω | ∀ i, (X ω ∩ B a i).Nonempty}
  have hsub : E ⊆ ⋃ a, C a := by
    intro ω hω
    obtain ⟨a, ha⟩ := hE hω
    exact mem_iUnion.mpr ⟨a, ha⟩
  calc
    P.real E ≤ P.real (⋃ a, C a) := measureReal_mono hsub
    _ ≤ ∑ a, P.real (C a) := measureReal_iUnion_fintype_le C
    _ ≤ ∑ a, ∏ i, (μ (B a i)).toReal := by
      apply Finset.sum_le_sum
      intro a ha
      exact poisson_real_disjoint_cells_occupied_le hX (B a) (hB a) (hfin a) (hdisj a)

/-- For uniformly small cells, the candidate-family bound reduces to the
number of candidates times the cell-intensity bound to the chain length. -/
theorem poisson_real_candidate_cells_uniform_le {d r : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : ι → Fin r → Set (Space d))
    (hB : ∀ a i, MeasurableSet (B a i)) (hfin : ∀ a i, μ (B a i) < ∞)
    (hdisj : ∀ a, Pairwise (Function.onFun Disjoint (B a)))
    (E : Set Ω) (hE : E ⊆ {ω | ∃ a, ∀ i, (X ω ∩ B a i).Nonempty})
    (c : ℝ) (hsmall : ∀ a i, (μ (B a i)).toReal ≤ c) :
    P.real E ≤ (Fintype.card ι : ℝ) * c ^ r := by
  calc
    P.real E ≤ ∑ a, ∏ i, (μ (B a i)).toReal :=
      poisson_real_candidate_cells_le hX B hB hfin hdisj E hE
    _ ≤ ∑ _a : ι, c ^ r := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        (∏ i, (μ (B a i)).toReal) ≤ ∏ _i : Fin r, c := by
          apply Finset.prod_le_prod
          · intro i hi
            exact ENNReal.toReal_nonneg
          · intro i hi
            exact hsmall a i
        _ = c ^ r := by simp
    _ = (Fintype.card ι : ℝ) * c ^ r := by simp

end ParetoPeeling.HigherDim
