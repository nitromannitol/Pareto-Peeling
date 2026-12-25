import ParetoPeeling.Steps.Thm81.TalagrandDistance
import Mathlib.MeasureTheory.Measure.Real

/-! # Small-radius convex-distance bounds

The elementary disjointness bound proves the product inequality for small
radii and supplies the base of the one-coordinate case.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- The convex-distance product inequality for squared radius at most three. -/
theorem talagrand_product_concentration_small_radius
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (∀ i, α i)) (hA : MeasurableSet A)
    (r : ℝ) (hr : 0 ≤ r) (hrsmall : r ^ 2 ≤ 3) :
    (Measure.pi μ A).toReal *
      (Measure.pi μ {x | r ≤ talagrandConvexDistance A x}).toReal ≤
        Real.exp (-(r ^ 2) / 4) := by
  let P := Measure.pi μ
  by_cases hrzero : r = 0
  · subst r
    have hp : (P A).toReal ≤ 1 := measureReal_le_one
    have hq : (P {x | (0 : ℝ) ≤ talagrandConvexDistance A x}).toReal ≤ 1 :=
      measureReal_le_one
    have hprod : (P A).toReal *
        (P {x | (0 : ℝ) ≤ talagrandConvexDistance A x}).toReal ≤ 1 := by
      calc
        _ ≤ 1 * (P {x | (0 : ℝ) ≤ talagrandConvexDistance A x}).toReal :=
          mul_le_mul_of_nonneg_right hp ENNReal.toReal_nonneg
        _ ≤ 1 := by simpa using hq
    simpa [P] using hprod
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hrzero)
    have hsub : {x | r ≤ talagrandConvexDistance A x} ⊆ Aᶜ := by
      intro x hx hxA
      have hd := talagrandConvexDistance_eq_zero_of_mem A hxA
      change r ≤ talagrandConvexDistance A x at hx
      rw [hd] at hx
      linarith
    have hq : (P {x | r ≤ talagrandConvexDistance A x}).toReal ≤ (P Aᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hsum : (P A).toReal + (P Aᶜ).toReal = 1 := by
      simpa [Measure.real] using (measureReal_add_measureReal_compl (μ := P) hA)
    have hp0 : 0 ≤ (P A).toReal := ENNReal.toReal_nonneg
    have hbound : (P A).toReal * (P Aᶜ).toReal ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((P A).toReal - (P Aᶜ).toReal)]
    have hexp := Real.add_one_le_exp (-(r ^ 2) / 4)
    have hproduct := mul_le_mul_of_nonneg_left hq hp0
    change (P A).toReal *
      (P {x | r ≤ talagrandConvexDistance A x}).toReal ≤ Real.exp (-(r ^ 2) / 4)
    nlinarith

/-- Talagrand's product inequality when the index has at most one element. -/
theorem talagrand_product_concentration_card_le_one
    (ι : Type) [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 1)
    (α : ι → Type) [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (∀ i, α i)) (hA : MeasurableSet A) (hne : A.Nonempty)
    (r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi μ A).toReal *
      (Measure.pi μ {x | r ≤ talagrandConvexDistance A x}).toReal ≤
        Real.exp (-(r ^ 2) / 4) := by
  by_cases hrsmall : r ≤ 1
  · apply talagrand_product_concentration_small_radius ι α μ A hA r hr
    nlinarith [sq_nonneg (r - 1)]
  · have hcard : (Fintype.card ι : ℝ) ≤ 1 := by exact_mod_cast hι
    have hempty : {x | r ≤ talagrandConvexDistance A x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hd := talagrandConvexDistance_le_card A hne x
      change r ≤ talagrandConvexDistance A x at hx
      linarith
    rw [hempty, measure_empty, ENNReal.toReal_zero, mul_zero]
    exact (Real.exp_pos _).le

end ParetoPeeling.HigherDim
