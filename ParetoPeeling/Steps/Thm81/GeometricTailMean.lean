import ParetoPeeling.Steps.Thm81.NatTailIntegral

/-! Bounds on means from geometric upper tails. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A bounded initial segment and a geometric tail have sum at most `m + 2`. -/
theorem ennreal_tsum_le_nat_add_two (a : ℕ → ℝ≥0∞) (m : ℕ)
    (hfirst : ∀ j, j < m → a j ≤ 1)
    (htail : ∀ j, a (j + m) ≤ (2⁻¹ : ℝ≥0∞) ^ j) :
    (∑' j, a j) ≤ (m : ℝ≥0∞) + 2 := by
  let e : ℕ ≃ ↥((↑(Finset.range m) : Set ℕ)ᶜ) := Equiv.ofBijective
    (fun j => ⟨j + m, by simp⟩) (by
      constructor
      · intro x y h
        have hh := congrArg Subtype.val h
        simp only at hh
        omega
      · intro x
        refine ⟨x.val - m, ?_⟩
        apply Subtype.ext
        have hx : m ≤ x.val := by simpa using x.property
        simp only
        omega)
  have he : (∑' x : ↥((↑(Finset.range m) : Set ℕ)ᶜ), a x.val) = ∑' j : ℕ, a (j + m) := by
    exact (e.tsum_eq (fun x => a x.val)).symm
  calc
    (∑' j, a j) = (∑ j ∈ Finset.range m, a j) + ∑' j, a (j + m) :=
      by rw [← he]; exact (ENNReal.sum_add_tsum_compl _ a).symm
    _ ≤ (m : ℝ≥0∞) + 2 := by
      apply add_le_add
      · calc
          ∑ j ∈ Finset.range m, a j ≤ ∑ _j ∈ Finset.range m, (1 : ℝ≥0∞) := by
            exact Finset.sum_le_sum fun j hj => hfirst j (Finset.mem_range.mp hj)
          _ = m := by simp
      · calc
          (∑' j, a (j + m)) ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j :=
            ENNReal.tsum_le_tsum htail
          _ = 2 := ENNReal.tsum_geometric_two

/-- A geometric tail gives a linear bound for the lower integral. -/
theorem lintegral_natCast_le_of_geometric_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    (hN : AEMeasurable N P) (m : ℕ)
    (htail : ∀ j : ℕ, P {ω | j + m < N ω} ≤ (2⁻¹ : ℝ≥0∞) ^ j) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂P ≤ (m : ℝ≥0∞) + 2 := by
  rw [lintegral_natCast_eq_tsum_tail hN]
  exact ennreal_tsum_le_nat_add_two (fun j => P {ω | j < N ω}) m
    (fun _ _ => prob_le_one) htail

end ParetoPeeling.HigherDim
