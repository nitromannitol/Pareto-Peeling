import ParetoPeeling.Steps.Thm81.FiniteCloudEvent

/-! Restriction of higher-dimensional Poisson clouds. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Restriction to a measurable set restricts the intensity of a Poisson
point process. -/
theorem poisson_process_restrict {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) {S : Set (Space d)} (hS : MeasurableSet S) :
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

/-- Restriction to a measurable subset preserves the homogeneous intensity
on that subset. -/
theorem poisson_process_restrict_domain {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {U S : Set (Space d)} {n : ℕ}
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    IsPoissonPointProcess P (fun ω => X ω ∩ S) (poissonIntensity S n) := by
  have h := poisson_process_restrict hX hS
  have heq : (poissonIntensity U n).restrict S = poissonIntensity S n := by
    simp only [poissonIntensity, restrict_withDensity hS, Measure.restrict_restrict_of_subset hSU]
  rwa [heq] at h

end ParetoPeeling.HigherDim
