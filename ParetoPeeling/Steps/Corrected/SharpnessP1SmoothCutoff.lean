import ParetoPeeling.Steps.Corrected.SharpnessP1CoreBound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth cutoffs for the sharpness density -/

open Set
open scoped ContDiff

namespace ParetoPeeling

/-- A smooth cutoff equal to one on `[a,b]` and zero outside its
`ε`-enlargement. -/
noncomputable def sharpnessP1_intervalCutoff (ε a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / ε + 1) *
    Real.smoothTransition ((b - x) / ε + 1)

theorem sharpnessP1_intervalCutoff_contDiff (ε a b : ℝ) :
    ContDiff ℝ ∞ (sharpnessP1_intervalCutoff ε a b) := by
  unfold sharpnessP1_intervalCutoff
  fun_prop

theorem sharpnessP1_intervalCutoff_nonneg (ε a b x : ℝ) :
    0 ≤ sharpnessP1_intervalCutoff ε a b x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem sharpnessP1_intervalCutoff_le_one (ε a b x : ℝ) :
    sharpnessP1_intervalCutoff ε a b x ≤ 1 := by
  unfold sharpnessP1_intervalCutoff
  nlinarith [Real.smoothTransition.nonneg ((x - a) / ε + 1),
    Real.smoothTransition.nonneg ((b - x) / ε + 1),
    Real.smoothTransition.le_one ((x - a) / ε + 1),
    Real.smoothTransition.le_one ((b - x) / ε + 1),
    mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one ((x - a) / ε + 1)))
      (Real.smoothTransition.nonneg ((b - x) / ε + 1))]

theorem sharpnessP1_intervalCutoff_eq_one {ε a b x : ℝ} (hε : 0 < ε)
    (ha : a ≤ x) (hb : x ≤ b) : sharpnessP1_intervalCutoff ε a b x = 1 := by
  unfold sharpnessP1_intervalCutoff
  rw [Real.smoothTransition.one_of_one_le (by
    have := div_nonneg (sub_nonneg.mpr ha) hε.le; linarith),
    Real.smoothTransition.one_of_one_le (by
      have := div_nonneg (sub_nonneg.mpr hb) hε.le; linarith), one_mul]

theorem sharpnessP1_intervalCutoff_eq_zero {ε a b x : ℝ} (hε : 0 < ε)
    (h : x ≤ a - ε ∨ b + ε ≤ x) : sharpnessP1_intervalCutoff ε a b x = 0 := by
  unfold sharpnessP1_intervalCutoff
  rcases h with h | h
  · have h' : (x - a) / ε + 1 ≤ 0 := by
      have : (x - a) / ε ≤ -1 := (div_le_iff₀ hε).2 (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h', zero_mul]
  · have h' : (b - x) / ε + 1 ≤ 0 := by
      have : (b - x) / ε ≤ -1 := (div_le_iff₀ hε).2 (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h', mul_zero]

/-- A product cutoff for a closed rectangle and its coordinate enlargement. -/
noncomputable def sharpnessP1_rectangleCutoff (ε a b c d : ℝ) (x : Plane) : ℝ :=
  sharpnessP1_intervalCutoff ε a b (x 0) * sharpnessP1_intervalCutoff ε c d (x 1)

theorem sharpnessP1_rectangleCutoff_contDiff (ε a b c d : ℝ) :
    ContDiff ℝ ∞ (sharpnessP1_rectangleCutoff ε a b c d) := by
  unfold sharpnessP1_rectangleCutoff
  exact ((sharpnessP1_intervalCutoff_contDiff ε a b).comp (by fun_prop)).mul
    ((sharpnessP1_intervalCutoff_contDiff ε c d).comp (by fun_prop))

theorem sharpnessP1_rectangleCutoff_bounds (ε a b c d : ℝ) (x : Plane) :
    0 ≤ sharpnessP1_rectangleCutoff ε a b c d x ∧
      sharpnessP1_rectangleCutoff ε a b c d x ≤ 1 := by
  unfold sharpnessP1_rectangleCutoff
  constructor
  · exact mul_nonneg (sharpnessP1_intervalCutoff_nonneg _ _ _ _)
      (sharpnessP1_intervalCutoff_nonneg _ _ _ _)
  · nlinarith [sharpnessP1_intervalCutoff_nonneg ε a b (x 0),
      sharpnessP1_intervalCutoff_nonneg ε c d (x 1),
      sharpnessP1_intervalCutoff_le_one ε a b (x 0),
      sharpnessP1_intervalCutoff_le_one ε c d (x 1),
      mul_nonneg (sub_nonneg.mpr (sharpnessP1_intervalCutoff_le_one ε a b (x 0)))
        (sharpnessP1_intervalCutoff_nonneg ε c d (x 1))]

theorem sharpnessP1_rectangleCutoff_eq_one {ε a b c d : ℝ} (hε : 0 < ε)
    {x : Plane} (hx : x ∈ rect (pt a c) (pt b d)) :
    sharpnessP1_rectangleCutoff ε a b c d x = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  simp only [pt_zero, pt_one] at h1 h2 h3 h4
  simp only [sharpnessP1_rectangleCutoff,
    sharpnessP1_intervalCutoff_eq_one hε h1 h2,
    sharpnessP1_intervalCutoff_eq_one hε h3 h4, one_mul]

theorem sharpnessP1_rectangleCutoff_eq_zero {ε a b c d : ℝ} (hε : 0 < ε)
    {x : Plane} (hx : x 0 ≤ a - ε ∨ b + ε ≤ x 0 ∨ x 1 ≤ c - ε ∨ d + ε ≤ x 1) :
    sharpnessP1_rectangleCutoff ε a b c d x = 0 := by
  rcases hx with h | h | h | h
  · rw [sharpnessP1_rectangleCutoff, sharpnessP1_intervalCutoff_eq_zero hε (Or.inl h), zero_mul]
  · rw [sharpnessP1_rectangleCutoff, sharpnessP1_intervalCutoff_eq_zero hε (Or.inr h), zero_mul]
  · rw [sharpnessP1_rectangleCutoff, sharpnessP1_intervalCutoff_eq_zero hε (Or.inl h), mul_zero]
  · rw [sharpnessP1_rectangleCutoff, sharpnessP1_intervalCutoff_eq_zero hε (Or.inr h), mul_zero]

end ParetoPeeling
