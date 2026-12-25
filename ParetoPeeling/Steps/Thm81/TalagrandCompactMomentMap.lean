import ParetoPeeling.Steps.Thm81.TalagrandCompactMoment

/-! # Mapped exponential moments of compact convex distances

Composition with a measurable map preserves the integrability and
positivity needed for fiberwise moment estimates.
-/

open MeasureTheory
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- A compact convex-distance exponential moment remains integrable and at
least one after composition with a measurable map. -/
theorem integrable_and_one_le_mapped_compact_moment
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] [OpensMeasurableSpace (∀ i, α i)]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Ω → ∀ i, α i) (hφ : Measurable φ)
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty) :
    Integrable (fun x => Real.exp ((talagrandConvexDistance A (φ x)) ^ 2 / 4)) μ ∧
      1 ≤ (∫ x, Real.exp ((talagrandConvexDistance A (φ x)) ^ 2 / 4) ∂μ) := by
  have hd := (measurable_talagrandConvexDistance_of_compact A hA hne).comp hφ
  have hm : Measurable (fun x => Real.exp ((talagrandConvexDistance A (φ x)) ^ 2 / 4)) :=
    ((hd.pow_const 2).div_const 4).exp
  have hi : Integrable (fun x => Real.exp ((talagrandConvexDistance A (φ x)) ^ 2 / 4)) μ := by
    apply Integrable.of_bound hm.aestronglyMeasurable
      (Real.exp ((Fintype.card ι : ℝ) ^ 2 / 4))
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hd0 := talagrandConvexDistance_nonneg A hne (φ x)
    have hdcard := talagrandConvexDistance_le_card A hne (φ x)
    have hcard : 0 ≤ (Fintype.card ι : ℝ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hdcard) (add_nonneg hd0 hcard)]
  refine ⟨hi, ?_⟩
  have h := integral_mono (integrable_const (1 : ℝ)) hi (fun x =>
    Real.one_le_exp (div_nonneg (sq_nonneg (talagrandConvexDistance A (φ x))) (by norm_num)))
  simpa using h

end ParetoPeeling.HigherDim
