import ParetoPeeling.Steps.Thm81.TalagrandCompactProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exponential moments and convex-distance tails

Markov's inequality turns a convex-distance exponential moment bound into
an outer-measure tail bound.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- An exponential moment bound gives the corresponding convex-distance tail
bound, including when the tail set is not known to be measurable. -/
theorem talagrand_tail_of_exp_moment
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] (μ : Measure (∀ i, α i)) [IsProbabilityMeasure μ]
    (A : Set (∀ i, α i)) (hne : A.Nonempty)
    (hint : Integrable (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)) μ)
    (hbound : (μ A).toReal *
      (∫ x, Real.exp ((talagrandConvexDistance A x) ^ 2 / 4) ∂μ) ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) :
    (μ A).toReal * (μ {x | r ≤ talagrandConvexDistance A x}).toReal ≤
      Real.exp (-(r ^ 2) / 4) := by
  let c := Real.exp (-(r ^ 2) / 4)
  let f : (∀ i, α i) → ℝ := fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hg : Integrable (fun x => c * f x) μ := hint.const_mul c
  have hge : ∀ x ∈ {x | r ≤ talagrandConvexDistance A x}, 1 ≤ c * f x := by
    intro x hx
    have hd := talagrandConvexDistance_nonneg A hne x
    have hs : r ^ 2 ≤ (talagrandConvexDistance A x) ^ 2 := sq_le_sq₀ hr hd |>.2 hx
    change 1 ≤ Real.exp (-(r ^ 2) / 4) * Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith
  have hm := hg.measure_le_integral (Filter.Eventually.of_forall (fun x =>
    mul_nonneg hc (Real.exp_pos _).le)) hge
  have hmr : (μ {x | r ≤ talagrandConvexDistance A x}).toReal ≤
      c * ∫ x, f x ∂μ := by
    have ht := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hm
    rw [ENNReal.toReal_ofReal] at ht
    · simpa only [integral_const_mul] using ht
    · exact integral_nonneg fun x => mul_nonneg hc (Real.exp_pos _).le
  calc
    _ ≤ (μ A).toReal * (c * ∫ x, f x ∂μ) :=
      mul_le_mul_of_nonneg_left hmr ENNReal.toReal_nonneg
    _ = c * ((μ A).toReal * ∫ x, f x ∂μ) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hbound hc
    _ = _ := by simp [c]

/-- Talagrand's convex-distance tail bound for compact events in a finite
product of compact second-countable Hausdorff spaces. -/
theorem talagrand_tail_fin_compact
    {n : ℕ} (α : Fin n → Type)
    [∀ i, TopologicalSpace (α i)] [∀ i, CompactSpace (α i)]
    [∀ i, T2Space (α i)] [∀ i, SecondCountableTopology (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, BorelSpace (α i)]
    [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty)
    (r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi μ A).toReal *
      (Measure.pi μ {x | r ≤ talagrandConvexDistance A x}).toReal ≤
        Real.exp (-(r ^ 2) / 4) := by
  have h := talagrand_exp_moment_fin_compact α μ A hA hne
  exact talagrand_tail_of_exp_moment (Measure.pi μ) A hne h.1 h.2 r hr

end ParetoPeeling.HigherDim
