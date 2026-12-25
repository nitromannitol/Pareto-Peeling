import ParetoPeeling.Steps.Corrected.SharpnessP1Wall

/-! # Restricting Poisson clouds to the sharpness walls -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling

/-- Restriction of a Poisson point process to a measurable set restricts its
intensity measure. -/
theorem sharpnessP1_poisson_restrict {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Plane} {μ : Measure Plane}
    (hX : IsPoissonPointProcess P X μ) {S : Set Plane} (hS : MeasurableSet S) :
    IsPoissonPointProcess P (fun ω => X ω ∩ S) (μ.restrict S) := by
  constructor
  · intro B hB hfinite
    rw [Measure.restrict_apply hB] at hfinite
    simpa only [inter_assoc, inter_comm S B] using hX.measurable_encard_inter (B ∩ S) (hB.inter hS) hfinite
  · intro B hB hfinite
    have hfinite' : μ (B ∩ S) < ∞ := by simpa only [Measure.restrict_apply hB] using hfinite
    simpa only [Measure.restrict_apply hB, inter_assoc, inter_comm S B] using
      hX.hasLaw_encard_inter (B ∩ S) (hB.inter hS) hfinite'
  · intro k B hB hf hd
    have hf' : ∀ i, μ (B i ∩ S) < ∞ := fun i => by
      simpa only [Measure.restrict_apply (hB i)] using hf i
    have hd' : Pairwise (Function.onFun Disjoint (fun i => B i ∩ S)) := by
      intro i j hij
      exact (hd hij).mono inter_subset_left inter_subset_left
    have h := hX.iIndepFun_encard_inter k (fun i => B i ∩ S)
      (fun i => (hB i).inter hS) hf' hd'
    simpa only [inter_assoc, inter_comm S (B _)] using h

/-- A Poisson cloud restricted to a measurable subset of its domain has the
same density on that subset. -/
theorem sharpnessP1_poisson_restrict_domain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Plane} {U S : Set Plane} {f : Plane → ℝ}
    (hX : IsPoissonPointProcess P X (poissonIntensity U f))
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    IsPoissonPointProcess P (fun ω => X ω ∩ S) (poissonIntensity S f) := by
  have h := sharpnessP1_poisson_restrict hX hS
  have heq : (poissonIntensity U f).restrict S = poissonIntensity S f := by
    simp only [poissonIntensity, restrict_withDensity hS, Measure.restrict_restrict_of_subset hSU]
  rwa [heq] at h

end ParetoPeeling
