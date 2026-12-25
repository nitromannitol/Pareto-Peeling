import ParetoPeeling.Steps.Thm81.TalagrandEventBound

/-! Uniform weights on finite certificates for product configurations. -/

open MeasureTheory Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- A certificate consisting of `a` coordinates, at least `a - b` of which
must change to reach the lower event, gives the finite-product concentration
bound used for longest chains. -/
theorem talagrand_product_bound_of_finite_certificates
    (hTal : TalagrandProductConcentrationInput)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A B : Set (∀ i, α i)) (hA : MeasurableSet A) (a b : ℕ)
    (ha : 0 < a) (hab : b ≤ a)
    (hcert : ∀ x ∈ B, ∃ S : Finset ι, S.card = a ∧
      ∀ y ∈ A, a - b ≤ (S.filter fun i => x i ≠ y i).card) :
    (Measure.pi μ A).toReal * (Measure.pi μ B).toReal ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  classical
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hsqrt : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.2 haR
  have hsqrt_sq : Real.sqrt (a : ℝ) ^ 2 = a := Real.sq_sqrt haR.le
  have habR : (0 : ℝ) ≤ (a : ℝ) - b := by exact sub_nonneg.mpr (by exact_mod_cast hab)
  have hmain := talagrand_product_event_bound_of_certificates hTal ι α μ A B hA
    (((a : ℝ) - b) / Real.sqrt a) (div_nonneg habR hsqrt.le) ?_
  · convert hmain using 1; congr 1
    field_simp
    nlinarith [hsqrt_sq]
  · intro x hx
    obtain ⟨S, hS, hdis⟩ := hcert x hx
    let w : ι → ℝ := fun i => if i ∈ S then (Real.sqrt a)⁻¹ else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      dsimp [w]
      split <;> positivity
    · have heq : (∑ i, (w i)^2) = (a : ℝ) * ((Real.sqrt a)⁻¹)^2 := by
        simp [w, hS]
      rw [heq]
      calc
        (a : ℝ) * (Real.sqrt a)⁻¹ ^ 2 = (Real.sqrt a)^2 * (Real.sqrt a)⁻¹ ^ 2 := by rw [hsqrt_sq]
        _ = 1 := by field_simp
        _ ≤ 1 := le_rfl
    · intro y hy
      have heq : (∑ i, if x i ≠ y i then w i else 0) =
          ((S.filter fun i => x i ≠ y i).card : ℝ) * (Real.sqrt a)⁻¹ := by
        simp [w, Finset.sum_ite, Finset.inter_comm]
        left
        congr 1
        ext i
        simp
      rw [heq]
      have hc : ((a - b : ℕ) : ℝ) ≤ ((S.filter fun i => x i ≠ y i).card : ℝ) := by
        exact_mod_cast hdis y hy
      rw [Nat.cast_sub hab] at hc
      exact (div_le_div_of_nonneg_right hc hsqrt.le).trans_eq (by simp [div_eq_mul_inv])

end ParetoPeeling.HigherDim
