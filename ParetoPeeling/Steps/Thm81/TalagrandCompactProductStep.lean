import ParetoPeeling.Steps.Thm81.TalagrandCompactFiberInduction
import ParetoPeeling.Steps.Thm81.TalagrandFinMeasurable
import ParetoPeeling.Steps.Thm81.TalagrandProjectionMeasure

/-! # Compact product moment induction step

Integrating the fiber bounds gives the next-dimensional compact-event
exponential-moment estimate.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- The compact-event moment estimate passes from the tail product to the
product with one additional coordinate. -/
theorem compact_product_moment_step
    {n : ℕ} {α : Fin (n + 1) → Type}
    [∀ i, TopologicalSpace (α i)] [∀ i, CompactSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] [BorelSpace (∀ i, α i)]
    [MeasurableSpace (∀ i : Fin n, α i.succ)]
    [OpensMeasurableSpace (∀ i : Fin n, α i.succ)]
    [MeasurableSpace (α 0)]
    [OpensMeasurableSpace ((∀ i : Fin n, α i.succ) × α 0)]
    (μ : Measure (∀ i : Fin n, α i.succ)) (ν : Measure (α 0))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty)
    (hind : ∀ K : Set (∀ i : Fin n, α i.succ), IsCompact K → K.Nonempty →
      Integrable (fun x => Real.exp ((talagrandConvexDistance K x) ^ 2 / 4)) μ ∧
        (μ K).toReal * (∫ x, Real.exp ((talagrandConvexDistance K x) ^ 2 / 4) ∂μ) ≤ 1) :
    Integrable (fun z : (∀ i : Fin n, α i.succ) × α 0 =>
      Real.exp ((talagrandConvexDistance A (Fin.cons z.2 z.1)) ^ 2 / 4)) (μ.prod ν) ∧
    ((μ.prod ν) ((fun z : (∀ i : Fin n, α i.succ) × α 0 =>
      Fin.cons z.2 z.1) ⁻¹' A)).toReal *
      (∫ z, Real.exp ((talagrandConvexDistance A (Fin.cons z.2 z.1)) ^ 2 / 4) ∂(μ.prod ν)) ≤ 1 := by
  let A' : Set ((∀ i : Fin n, α i.succ) × α 0) :=
    (fun z => Fin.cons z.2 z.1) ⁻¹' A
  let B : Set (∀ i : Fin n, α i.succ) := Fin.tail '' A
  let p := (μ B).toReal
  let a := ((μ.prod ν) A').toReal
  let q : α 0 → ℝ := fun y => (μ {x | Fin.cons y x ∈ A}).toReal
  let H : ((∀ i : Fin n, α i.succ) × α 0) → ℝ :=
    fun z => (talagrandConvexDistance A (Fin.cons z.2 z.1)) ^ 2 / 4
  have hA' : IsCompact A' := isCompact_fin_cons_pair_preimage A hA
  have hA'm : MeasurableSet A' := hA'.isClosed.measurableSet
  have hcons : Measurable (fun z : (∀ i : Fin n, α i.succ) × α 0 => Fin.cons z.2 z.1) :=
    measurable_fin_cons_pair
  have hM : Integrable (fun z => Real.exp (H z)) (μ.prod ν) :=
    (integrable_and_one_le_mapped_compact_moment (μ.prod ν)
      (fun z : (∀ i : Fin n, α i.succ) × α 0 => Fin.cons z.2 z.1)
      hcons A hA hne).1
  refine ⟨hM, ?_⟩
  change a * (∫ z, Real.exp (H z) ∂(μ.prod ν)) ≤ 1
  by_cases ha0 : a = 0
  · simp [ha0]
  · have ha : 0 < a := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)
    have hproj : Prod.fst '' A' = B := by
      ext x
      constructor
      · rintro ⟨⟨x', y'⟩, hx, rfl⟩
        exact ⟨Fin.cons y' x', hx, by simp⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(Fin.tail z, z 0), ?_, rfl⟩
        simpa [A'] using hz
    have hale : a ≤ p := by
      have hm := measure_prod_le_fst_projection μ ν A'
      have ht := ENNReal.toReal_mono (measure_ne_top μ _) hm
      simpa only [hproj] using ht
    have hp : 0 < p := lt_of_lt_of_le ha hale
    have hsection (y : α 0) : ((fun x => (x, y)) ⁻¹' A') =
        {x | Fin.cons y x ∈ A} := rfl
    have hq : Integrable q ν := by
      change Integrable (fun y => (μ {x | Fin.cons y x ∈ A}).toReal) ν
      simpa only [hsection] using integrable_section_probability μ ν A' hA'm
    have hmean : (∫ y, q y ∂ν) = a := by
      change (∫ y, (μ {x | Fin.cons y x ∈ A}).toReal ∂ν) = ((μ.prod ν) A').toReal
      simpa only [hsection] using integral_section_probability μ ν A' hA'm
    have hfiber : ∀ y, (∫ x, Real.exp (H (x, y)) ∂μ) ≤ (2 - q y / p) / p := by
      intro y
      have h := compact_fiber_moment_bound_of_induction μ A hA hne y
        (measurable_fin_cons_fixed y) hp hind
      exact h.2
    have hbound := product_integral_exp_le_of_fiber_bounds μ ν q H a p ha hp hq hM hmean hfiber
    have hmul := mul_le_mul_of_nonneg_left hbound ha.le
    have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ha)
    simpa only [hinv] using hmul

end ParetoPeeling.HigherDim
