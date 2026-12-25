import ParetoPeeling.Steps.Thm81.GeometricTailMean

/-! Mean bounds from a moderate-deviation bound and a geometric far tail. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A bounded initial segment, a uniformly small intermediate segment, and a
geometric far tail control the sum of a nonnegative sequence. -/
theorem ennreal_tsum_le_two_stage (f : ℕ → ℝ≥0∞) (a b : ℕ) (p : ℝ≥0∞)
    (hfirst : ∀ i, i < a → f i ≤ 1)
    (hmiddle : ∀ j, j < b → f (j + a) ≤ p)
    (hfar : ∀ j, f (j + (a + b)) ≤ (2⁻¹ : ℝ≥0∞) ^ j) :
    (∑' i, f i) ≤ (a : ℝ≥0∞) + b * p + 2 := by
  have hsplit (k : ℕ) : (∑' i, f i) =
      (∑ i ∈ Finset.range k, f i) + ∑' j, f (j + k) := by
    let e : ℕ ≃ ↥((↑(Finset.range k) : Set ℕ)ᶜ) := Equiv.ofBijective
      (fun j => ⟨j + k, by simp⟩) (by
        constructor
        · intro x y h
          have hh := congrArg Subtype.val h
          simp only at hh
          omega
        · intro x
          refine ⟨x.val - k, ?_⟩
          apply Subtype.ext
          have hx : k ≤ x.val := by simpa using x.property
          simp only
          omega)
    have he : (∑' x : ↥((↑(Finset.range k) : Set ℕ)ᶜ), f x.val) =
        ∑' j : ℕ, f (j + k) := (e.tsum_eq (fun x => f x.val)).symm
    rw [← he]
    exact (ENNReal.sum_add_tsum_compl _ f).symm
  rw [hsplit (a + b), Finset.sum_range_add]
  have h₁ : (∑ i ∈ Finset.range a, f i) ≤ (a : ℝ≥0∞) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range a, (1 : ℝ≥0∞) := by
        exact Finset.sum_le_sum fun i hi => hfirst i (Finset.mem_range.mp hi)
      _ = _ := by simp
  have h₂ : (∑ i ∈ Finset.range b, f (a + i)) ≤ (b : ℝ≥0∞) * p := by
    calc
      _ ≤ ∑ _i ∈ Finset.range b, p := by
        apply Finset.sum_le_sum
        intro i hi
        simpa [Nat.add_comm] using hmiddle i (Finset.mem_range.mp hi)
      _ = _ := by simp
  have h₃ : (∑' j, f (j + (a + b))) ≤ 2 := by
    calc
      _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.tsum_le_tsum hfar
      _ = 2 := ENNReal.tsum_geometric_two
  exact add_le_add (add_le_add h₁ h₂) h₃

/-- A tail bound on an intermediate window together with a geometric far tail
bounds the expectation of an integer-valued observable. -/
theorem lintegral_natCast_le_of_two_stage_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    (hN : AEMeasurable N P) (a b : ℕ) (p : ℝ≥0∞)
    (hmiddle : ∀ j, j < b → P {ω | j + a < N ω} ≤ p)
    (hfar : ∀ j, P {ω | j + (a + b) < N ω} ≤ (2⁻¹ : ℝ≥0∞) ^ j) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂P ≤ (a : ℝ≥0∞) + b * p + 2 := by
  rw [lintegral_natCast_eq_tsum_tail hN]
  exact ennreal_tsum_le_two_stage _ a b p (fun _ _ => prob_le_one) hmiddle hfar

/-- A single deviation probability controls all intermediate tails; the far
geometric tail then bounds the real expectation. -/
theorem integral_natCast_le_of_two_stage_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    (hN : AEMeasurable N P) (hint : Integrable (fun ω => (N ω : ℝ)) P)
    (a b : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞)
    (hmid : P {ω | a < N ω} ≤ p)
    (hfar : ∀ j, P {ω | j + (a + b) < N ω} ≤ (2⁻¹ : ℝ≥0∞) ^ j) :
    (∫ ω, (N ω : ℝ) ∂P) ≤ (a : ℝ) + b * p.toReal + 2 := by
  have hmid' : ∀ j, j < b → P {ω | j + a < N ω} ≤ p := by
    intro j _
    apply (measure_mono ?_).trans hmid
    intro ω hω
    simp only [mem_setOf_eq] at hω ⊢
    omega
  have h := lintegral_natCast_le_of_two_stage_tail hN a b p hmid' hfar
  have hfin : (a : ℝ≥0∞) + b * p + 2 ≠ ∞ := by
    finiteness
  have hreal := ENNReal.toReal_mono hfin h
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (N ω)) hint.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  refine hreal.trans ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul]
  simp

/-- The expectation bound in terms of the actual moderate-deviation
probability. -/
theorem integral_natCast_le_of_tail_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    (hN : AEMeasurable N P) (hint : Integrable (fun ω => (N ω : ℝ)) P)
    (a b : ℕ)
    (hfar : ∀ j, P {ω | j + (a + b) < N ω} ≤ (2⁻¹ : ℝ≥0∞) ^ j) :
    (∫ ω, (N ω : ℝ) ∂P) ≤ (a : ℝ) + b * P.real {ω | a < N ω} + 2 := by
  exact integral_natCast_le_of_two_stage_tail hN hint a b _ (measure_ne_top P _)
    le_rfl hfar

/-- A lower-tail probability gives a lower bound on the expectation. -/
theorem lower_tail_mul_le_integral_natCast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}
    (hint : Integrable (fun ω => (N ω : ℝ)) P) (a : ℕ) :
    (a : ℝ) * (1 - P.real {ω | N ω < a}) ≤ ∫ ω, (N ω : ℝ) ∂P := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (N ω)) hint (a : ℝ)
  have heq : {ω | (a : ℝ) ≤ (N ω : ℝ)} = {ω | a ≤ N ω} := by
    ext ω
    simp only [mem_setOf_eq, Nat.cast_le]
  rw [heq] at hmarkov
  have hcover : {ω | N ω < a} ∪ {ω | a ≤ N ω} = univ := by
    ext ω
    simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
    omega
  have hsum := measureReal_union_le (μ := P) {ω | N ω < a} {ω | a ≤ N ω}
  rw [hcover] at hsum
  have hone : P.real univ = 1 := by simp
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  nlinarith

end ParetoPeeling.HigherDim
