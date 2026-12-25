import ParetoPeeling.Steps.Thm81.TalagrandMomentTail
import Mathlib.MeasureTheory.Measure.Regular

/-! # Compact approximation of event bounds

An upper bound uniform over compact subsets extends to a measurable set
by inner regularity.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- A product bound uniform over compact subsets extends to the whole event. -/
theorem measureReal_mul_le_of_compact_subsets
    {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (E : Set X) (hE : MeasurableSet E) (b C : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hbound : ∀ K ⊆ E, IsCompact K → (μ K).toReal * b ≤ C) :
    (μ E).toReal * b ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, hKE, hK, hlt⟩ :=
    hE.exists_isCompact_lt_add (measure_ne_top μ E) (ENNReal.ofReal_pos.mpr hε).ne'
  have hreal : (μ E).toReal < (μ K).toReal + ε := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ E)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩)).2 hlt
    simpa only [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] using h
  have hmul := mul_le_mul_of_nonneg_right hreal.le hb0
  have hεb : ε * b ≤ ε := by nlinarith
  have hKbound := hbound K hKE hK
  nlinarith

end ParetoPeeling.HigherDim
