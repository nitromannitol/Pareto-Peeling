import ParetoPeeling.Steps.Thm81.PoissonIntensityConcentration

/-! Medians of integer-valued observables under a probability measure. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Every natural-valued observable has a median in the two-tail sense.
Measurability is unnecessary: the statement uses the outer measure of each tail. -/
theorem exists_nat_median {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℕ) :
    ∃ m : ℕ, 1 / 2 ≤ P.real {ω | Z ω ≤ m} ∧
      1 / 2 ≤ P.real {ω | m ≤ Z ω} := by
  classical
  let S : ℕ → Set Ω := fun n => {ω | Z ω ≤ n}
  have hmono : Monotone S := by
    intro i j hij ω hω
    exact le_trans hω hij
  have hunion : (⋃ n, S n) = univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨Z ω, by simp [S]⟩
  have hex : ∃ n, 1 / 2 ≤ P.real (S n) := by
    by_contra h
    push Not at h
    have hbound : ∀ n, P (S n) ≤ (1 / 2 : ℝ≥0∞) := by
      intro n
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      simpa [Measure.real] using (le_of_lt (h n))
    have htotal : P univ ≤ (1 / 2 : ℝ≥0∞) := by
      rw [← hunion, hmono.measure_iUnion]
      exact iSup_le hbound
    simp at htotal
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hfind : Nat.find hex with
  | zero => simp; norm_num
  | succ k =>
    have hsmall : P.real (S k) < 1 / 2 := by
      have hk : k < Nat.find hex := by rw [hfind]; omega
      exact lt_of_not_ge (Nat.find_min hex hk)
    have hcover : S k ∪ {ω | k + 1 ≤ Z ω} = univ := by
      ext ω
      simp only [S, mem_union, mem_setOf_eq, mem_univ, iff_true]
      omega
    have hsum := measureReal_union_le (μ := P) (S k) {ω | k + 1 ≤ Z ω}
    rw [hcover] at hsum
    have : P.real univ = 1 := by simp
    linarith

end ParetoPeeling.HigherDim
