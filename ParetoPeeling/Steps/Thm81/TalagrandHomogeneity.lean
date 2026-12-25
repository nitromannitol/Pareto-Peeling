import ParetoPeeling.Steps.Thm81.TalagrandDistance
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-! # Homogeneity of weighted disagreement bounds

Arbitrary nonnegative weights are controlled by the convex distance times
their Euclidean norm. This supports the product induction.
-/

open MeasureTheory Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The weighted disagreement infimum is bounded by the weight norm times
Talagrand's convex distance. -/
theorem weighted_disagreement_inf_le
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (hA : A.Nonempty) (x : ∀ i, α i)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    sInf ((fun y : ∀ i, α i => ∑ i, if x i ≠ y i then v i else 0) '' A) ≤
      Real.sqrt (∑ i, (v i)^2) * talagrandConvexDistance A x := by
  classical
  let q := Real.sqrt (∑ i, (v i)^2)
  have hsum : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg fun i hi => sq_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : q ^ 2 = ∑ i, (v i)^2 := Real.sq_sqrt hsum
  by_cases hq : q = 0
  · have hz : ∀ i, v i = 0 := by
      intro i
      have hs : (v i)^2 ≤ ∑ j, (v j)^2 :=
        Finset.single_le_sum (fun j hj => sq_nonneg (v j)) (Finset.mem_univ i)
      rw [← hsq, hq] at hs
      nlinarith [sq_nonneg (v i)]
    have hvzero : v = 0 := funext hz
    subst v
    simp [Set.Nonempty.image_const hA]
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    have hn : ∑ i, (v i / q)^2 ≤ 1 := by
      calc
        ∑ i, (v i / q)^2 = (∑ i, (v i)^2) / q^2 := by
          simp_rw [div_pow]
          rw [Finset.sum_div]
        _ = 1 := by rw [← hsq, div_self (pow_ne_zero 2 hq)]
        _ ≤ 1 := le_rfl
    let D : (∀ i, α i) → ℝ := fun y => ∑ i, if x i ≠ y i then v i else 0
    have hb : BddBelow (D '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      apply Finset.sum_nonneg
      intro i hi
      split <;> simp_all
    have hsep : ∀ y ∈ A, sInf (D '' A) / q ≤
        ∑ i, if x i ≠ y i then v i / q else 0 := by
      intro y hy
      have hybound : sInf (D '' A) ≤ D y := csInf_le hb ⟨y, hy, rfl⟩
      have heq : (∑ i, if x i ≠ y i then v i / q else 0) = D y / q := by
        dsimp [D]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        split <;> simp
      rw [heq]
      exact div_le_div_of_nonneg_right hybound hq0
    have hc := le_talagrandConvexDistance_of_weight A hA x (fun i => v i / q)
      (fun i => div_nonneg (hv i) hq0) hn (sInf (D '' A) / q) hsep
    change sInf (D '' A) ≤ q * talagrandConvexDistance A x
    simpa [mul_comm] using (div_le_iff₀ hqpos).mp hc

end ParetoPeeling.HigherDim
