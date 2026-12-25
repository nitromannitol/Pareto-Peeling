import ParetoPeeling.Steps.Thm81.TalagrandDistance
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Exponential-moment base case

The convex distance vanishes on a product with no coordinates, yielding
the base case of the product induction.
-/

open MeasureTheory
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The convex distance to a nonempty set vanishes when there are no coordinates. -/
theorem talagrandConvexDistance_eq_zero_of_isEmpty
    {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (hne : A.Nonempty) (x : ∀ i, α i) :
    talagrandConvexDistance A x = 0 := by
  apply le_antisymm
  · simpa using talagrandConvexDistance_le_card A hne x
  · exact talagrandConvexDistance_nonneg A hne x

/-- The product exponential-moment bound holds in zero dimensions. -/
theorem talagrand_exp_moment_of_isEmpty
    (ι : Type) [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (α : ι → Type) [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (∀ i, α i)) (hne : A.Nonempty) :
    Integrable (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)) (Measure.pi μ) ∧
      (Measure.pi μ A).toReal *
        (∫ x, Real.exp ((talagrandConvexDistance A x) ^ 2 / 4) ∂(Measure.pi μ)) ≤ 1 := by
  have hfun : (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)) = fun _ => 1 := by
    funext x
    simp [talagrandConvexDistance_eq_zero_of_isEmpty A hne x]
  rw [hfun]
  refine ⟨integrable_const 1, ?_⟩
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one] using
    (measureReal_le_one (μ := Measure.pi μ) (s := A))

end ParetoPeeling.HigherDim
