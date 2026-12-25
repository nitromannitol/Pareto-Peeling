import ParetoPeeling.Steps.Thm81.TalagrandSectionPruning

/-! # Lifting positive product sections

Positive sections of a coded product event contain images of points in the
original product, with the complementary coordinates held fixed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A positive coded section has a lift agreeing with the prescribed point
on coordinates outside the section. -/
theorem exists_lift_of_positive_section
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i → β i) (hf : ∀ i, Measurable (f i))
    (B : Set (∀ i, β i)) (hB : MeasurableSet B)
    (s : Finset ι) (x : ∀ i, α i) (y : ∀ i, β i)
    (hxy : ∀ i ∉ s, f i (x i) = y i)
    (hpos : 0 < lmarginal (fun i => (μ i).map (f i)) s
      (B.indicator (fun _ => (1 : ℝ≥0∞))) y) :
    ∃ z : (∀ i, α i), (fun i => f i (z i)) ∈ B ∧ ∀ i ∉ s, z i = x i := by
  let ν : ∀ i, Measure (β i) := fun i => (μ i).map (f i)
  letI (i : ι) : IsProbabilityMeasure (ν i) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
  let D : Set (∀ i : s, β i) := {v | Function.updateFinset y s v ∈ B}
  have hDm : MeasurableSet D := hB.preimage measurable_updateFinset
  have hposD : 0 < Measure.pi (fun i : s => ν i) D := by
    change 0 < ∫⁻ v : (∀ i : s, β i), B.indicator (fun _ => (1 : ℝ≥0∞))
      (Function.updateFinset y s v) ∂Measure.pi (fun i : s => ν i) at hpos
    have heq : (fun v : (∀ i : s, β i) => B.indicator (fun _ => (1 : ℝ≥0∞))
        (Function.updateFinset y s v)) = D.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext v
      by_cases hv : Function.updateFinset y s v ∈ B <;> simp [D, hv]
    rw [heq, lintegral_indicator_fun_one hDm] at hpos
    exact hpos
  let g : (∀ i : s, α i) → (∀ i : s, β i) := fun u i => f i (u i)
  have hgm : Measurable g := measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)
  have hmap : (Measure.pi (fun i : s => μ i)).map g = Measure.pi (fun i : s => ν i) :=
    Measure.pi_map_pi (fun i : s => (hf i).aemeasurable)
  have hpre : 0 < Measure.pi (fun i : s => μ i) (g ⁻¹' D) := by
    rw [← Measure.map_apply hgm hDm, hmap]
    exact hposD
  have hne : (g ⁻¹' D).Nonempty := by
    by_contra h
    have hz : g ⁻¹' D = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [hz] at hpre
  obtain ⟨u, hu⟩ := hne
  refine ⟨Function.updateFinset x s u, ?_, ?_⟩
  · have heq : (fun i => f i (Function.updateFinset x s u i)) =
        Function.updateFinset y s (g u) := by
      funext i
      by_cases hi : i ∈ s
      · simp [Function.updateFinset, hi, g]
      · simp [Function.updateFinset, hi, hxy i hi]
    rw [heq]
    exact hu
  · intro i hi
    simp [Function.updateFinset, hi]

/-- Every point of the positive-section core lifts to the original event
while preserving all coordinate agreements with a given original point. -/
theorem exists_agreement_lift_of_positiveSectionCore
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i → β i) (hf : ∀ i, Measurable (f i))
    (B : Set (∀ i, β i)) (hB : MeasurableSet B)
    (x : ∀ i, α i) (y : ∀ i, β i)
    (hy : y ∈ positiveSectionCore (fun i => (μ i).map (f i)) B) :
    ∃ z : (∀ i, α i), (fun i => f i (z i)) ∈ B ∧
      ∀ i, f i (x i) = y i → x i = z i := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i => f i (x i) ≠ y i)
  have hxy : ∀ i ∉ s, f i (x i) = y i := by
    intro i hi
    simpa [s] using hi
  obtain ⟨z, hz, hzx⟩ := exists_lift_of_positive_section μ f hf B hB s x y hxy (hy.2 s)
  refine ⟨z, hz, ?_⟩
  intro i hi
  have his : i ∉ s := by simp [s, hi]
  exact (hzx i his).symm

end ParetoPeeling.HigherDim
