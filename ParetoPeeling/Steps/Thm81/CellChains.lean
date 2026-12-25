import ParetoPeeling.Steps.Thm81.CellEvents

/-! Deterministic chain bounds from occupied, ordered cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- If every cell in a sequence is occupied, the cells are disjoint, and
every point in an earlier cell precedes every point in a later cell, then
the cloud has a chain at least as long as the sequence. -/
theorem coneLongestChain_ge_of_ordered_cells {d n : ℕ} (K A : Set (Space d))
    (B : Fin n → Set (Space d))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (horder : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, ConeLE K x y)
    (hocc : ∀ i, (A ∩ B i).Nonempty) :
    (n : ℕ∞) ≤ coneLongestChain K A := by
  classical
  choose x hx using hocc
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have h := Set.disjoint_left.mp (hdisj hne) (hx i).2
    exact h (hij ▸ (hx j).2)
  have hchain : IsChain (ConeLE K) (Set.range x) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h => hne (congrArg x h)) with hij | hji
    · exact Or.inl (horder i j hij (x i) (hx i).2 (x j) (hx j).2)
    · exact Or.inr (horder j i hji (x j) (hx j).2 (x i) (hx i).2)
  have hsub : Set.range x ⊆ A := by
    rintro _ ⟨i, rfl⟩
    exact (hx i).1
  have hcard : (Set.range x).encard = (n : ℕ∞) := by
    rw [← Set.image_univ, hinj.encard_image]
    simp
  rw [← hcard, coneLongestChain_eq_chainHeight]
  exact Set.encard_le_chainHeight_of_isChain A _ hsub hchain

/-- Occupancy of a finite family of cells is measurable from the count
specification of a Poisson cloud. -/
theorem poisson_measurable_cell_occupancy {d n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    {μ : Measure (Space d)} (hX : IsPoissonPointProcess P X μ)
    (B : Fin n → Set (Space d)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, μ (B i) < ∞) :
    MeasurableSet {ω | ∀ i, (X ω ∩ B i).Nonempty} := by
  simp only [← Set.encard_ne_zero]
  convert MeasurableSet.iInter (fun i =>
    ((measurableSet_singleton 0).compl.preimage (hX.measurable_encard_inter _ (hB i) (hfin i)))) using 1
  ext ω
  simp

/-- For disjoint cells, simultaneous occupancy has a probability determined
only by the intensity measure. -/
theorem poisson_cell_occupancy_eq {d n : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : Ω → Set (Space d)} {Y : Ω' → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (hY : IsPoissonPointProcess P' Y μ)
    (B : Fin n → Set (Space d)) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, μ (B i) < ∞) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    P {ω | ∀ i, (X ω ∩ B i).Nonempty} = P' {ω | ∀ i, (Y ω ∩ B i).Nonempty} := by
  simpa only [mem_setOf_eq, Set.encard_ne_zero] using
    poisson_joint_count_event_eq hX hY B hB hfin hdisj
      {v | ∀ i, v i ≠ 0} (Set.to_countable _).measurableSet

end ParetoPeeling.HigherDim
