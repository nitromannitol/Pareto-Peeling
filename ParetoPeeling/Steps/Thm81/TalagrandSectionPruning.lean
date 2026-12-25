import Mathlib.MeasureTheory.Integral.Marginal

/-! # Positive-section pruning

A measurable product event loses no mass when points on null coordinate
sections are removed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Points of a measurable product event whose section over a prescribed set
of coordinates has zero measure form a null set. -/
theorem measure_zero_null_sections
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (B : Set (∀ i, α i)) (hB : MeasurableSet B) (s : Finset ι) :
    Measure.pi μ {x | x ∈ B ∧
      lmarginal μ s (B.indicator (fun _ => (1 : ℝ≥0∞))) x = 0} = 0 := by
  let F : (∀ i, α i) → ℝ≥0∞ := B.indicator (fun _ => 1)
  let N : Set (∀ i, α i) := {x | x ∈ B ∧ lmarginal μ s F x = 0}
  have hFm : Measurable F := measurable_const.indicator hB
  have hNm : MeasurableSet N := hB.inter ((hFm.lmarginal μ) (measurableSet_singleton 0))
  have hNsub : N ⊆ B := fun _ hx => hx.1
  have hNfun : N.indicator (fun _ => (1 : ℝ≥0∞)) ≤ F := by
    exact indicator_le_indicator_of_subset hNsub (fun _ => zero_le)
  have hNmarg : lmarginal μ s (N.indicator (fun _ => (1 : ℝ≥0∞))) = 0 := by
    funext x
    change lmarginal μ s (N.indicator (fun _ => (1 : ℝ≥0∞))) x = 0
    by_cases hx : lmarginal μ s F x = 0
    · have hl := lmarginal_mono (μ := μ) (s := s) hNfun x
      rw [hx] at hl
      exact le_antisymm hl zero_le
    · have hnone (y : ∀ i : s, α i) : Function.updateFinset x s y ∉ N := by
        intro hy
        apply hx
        calc
          lmarginal μ s F x = lmarginal μ s F (Function.updateFinset x s y) := by
            apply lmarginal_congr
            intro i hi
            simp [Function.updateFinset, hi]
          _ = 0 := hy.2
      simp only [lmarginal]
      apply lintegral_eq_zero_of_ae_eq_zero
      exact Filter.Eventually.of_forall fun y => indicator_of_notMem (hnone y) _
  have hzero : lmarginal μ s (fun _ => 0) = 0 := by
    funext x
    simp [lmarginal]
  have hwhole := lintegral_eq_of_lmarginal_eq s
    (measurable_const.indicator hNm) (measurable_const (a := (0 : ℝ≥0∞)))
    (hNmarg.trans hzero.symm)
  change Measure.pi μ N = 0
  simpa only [lintegral_indicator_fun_one hNm, lintegral_zero] using hwhole

/-- The part of an event whose sections have positive measure for every
choice of the integrated coordinates. -/
def positiveSectionCore
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (B : Set (∀ i, α i)) : Set (∀ i, α i) :=
  {x | x ∈ B ∧ ∀ s : Finset ι,
    0 < lmarginal μ s (B.indicator (fun _ => (1 : ℝ≥0∞))) x}

/-- Positive-section pruning preserves measurability and product measure. -/
theorem positiveSectionCore_measurable_measure
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (B : Set (∀ i, α i)) (hB : MeasurableSet B) :
    MeasurableSet (positiveSectionCore μ B) ∧
      Measure.pi μ (positiveSectionCore μ B) = Measure.pi μ B := by
  let F : (∀ i, α i) → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hFm : Measurable F := measurable_const.indicator hB
  have hcore : MeasurableSet (positiveSectionCore μ B) := by
    have hset : positiveSectionCore μ B =
        B ∩ ⋂ s : Finset ι, {x | 0 < lmarginal μ s F x} := by
      ext x
      simp [positiveSectionCore, F]
    rw [hset]
    exact hB.inter (MeasurableSet.iInter fun s => measurableSet_lt measurable_const (hFm.lmarginal μ))
  have hsub : positiveSectionCore μ B ⊆ B := fun _ hx => hx.1
  have hnull : Measure.pi μ (B \ positiveSectionCore μ B) = 0 := by
    apply measure_mono_null (t := ⋃ s : Finset ι, {x | x ∈ B ∧ lmarginal μ s F x = 0})
    · intro x hx
      obtain ⟨hxB, hxn⟩ := hx
      have hn : ¬ ∀ s : Finset ι, 0 < lmarginal μ s F x := by
        intro h
        exact hxn ⟨hxB, h⟩
      push Not at hn
      obtain ⟨s, hs⟩ := hn
      exact mem_iUnion.mpr ⟨s, hxB, le_antisymm hs zero_le⟩
    · apply measure_iUnion_null
      intro s
      exact measure_zero_null_sections μ B hB s
  exact ⟨hcore, measure_eq_measure_of_null_sdiff hsub hnull⟩

end ParetoPeeling.HigherDim
