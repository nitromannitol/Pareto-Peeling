import ParetoPeeling.Steps.Thm81.UnitGrid

/-! Poisson chain bound on a uniform unit grid. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A Poisson chain in the unit cube is bounded by the ordered-cell count
and the quadratic collision error, for any equal-mass grid intensity. -/
theorem poisson_unitGrid_chain_le {d r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hfin : ∀ a : Fin d → Fin (n + 1), μ (unitGridCell a) < ∞)
    (hmass : ∀ a : Fin d → Fin (n + 1), (μ (unitGridCell a)).toReal = c) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ unitGridCube d) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ((Nat.multichoose (n + 1) r) ^ d : ℕ) * c ^ r +
        ((n + 1) ^ d : ℕ) * c ^ 2 := by
  have h := poisson_real_ordered_chain_grid_le (r := r) hX (unitGridCube d)
    (unitGridCell (d := d) (n := n)) (unitGridLabel n)
    measurableSet_unitGridCell hfin pairwise_disjoint_unitGridCell
    (fun _ hx => mem_unitGridCell_label n hx)
    (fun x _ y _ hxy => unitGridLabel_mono n x y hxy)
    c hc (fun a => (hmass a).le)
  simpa only [hmass, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one] using h

end ParetoPeeling.HigherDim
