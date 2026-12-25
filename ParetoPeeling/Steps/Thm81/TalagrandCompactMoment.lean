import ParetoPeeling.Steps.Thm81.TalagrandCompactMeasurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Exponential moments of compact convex distances

The dimension bound and compact-set measurability imply integrability and
positivity of the exponential moment.
-/

open MeasureTheory
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The exponential moment of the distance to a compact nonempty set is
integrable under a probability measure. -/
theorem integrable_exp_talagrandConvexDistance_sq
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] [OpensMeasurableSpace (∀ i, α i)]
    (μ : Measure (∀ i, α i)) [IsProbabilityMeasure μ]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty) :
    Integrable (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)) μ := by
  have hd := measurable_talagrandConvexDistance_of_compact A hA hne
  have hm : Measurable (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)) :=
    ((hd.pow_const 2).div_const 4).exp
  apply Integrable.of_bound hm.aestronglyMeasurable
    (Real.exp ((Fintype.card ι : ℝ) ^ 2 / 4))
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hd0 := talagrandConvexDistance_nonneg A hne x
  have hdcard := talagrandConvexDistance_le_card A hne x
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hdcard) (add_nonneg hd0 hcard)]

/-- The exponential moment is at least one. -/
theorem integrable_and_one_le_integral_exp_talagrandConvexDistance_sq
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] [OpensMeasurableSpace (∀ i, α i)]
    (μ : Measure (∀ i, α i)) [IsProbabilityMeasure μ]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty) :
    Integrable (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)) μ ∧
      1 ≤ (∫ x, Real.exp ((talagrandConvexDistance A x) ^ 2 / 4) ∂μ) := by
  have hi := integrable_exp_talagrandConvexDistance_sq μ A hA hne
  refine ⟨hi, ?_⟩
  have h := integral_mono (integrable_const (1 : ℝ)) hi (fun x =>
    Real.one_le_exp (div_nonneg (sq_nonneg (talagrandConvexDistance A x)) (by norm_num)))
  simpa using h

end ParetoPeeling.HigherDim
