import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothDensity
import ParetoPeeling.Steps.Corrected.SharpnessP1Poisson

/-! # Constant-intensity restrictions of a smooth cloud -/

open Set MeasureTheory ProbabilityTheory Filter

namespace ParetoPeeling

/-- Restricting a Poisson cloud to a measurable region where its density is
constant gives the constant-density process on that region. -/
theorem sharpnessP1_poisson_restrict_constant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Plane} {U S : Set Plane} {f : Plane → ℝ} {c : ℝ}
    (hX : IsPoissonPointProcess P X (poissonIntensity U f))
    (hS : MeasurableSet S) (hSU : S ⊆ U) (hf : ∀ x ∈ S, f x = c) :
    IsPoissonPointProcess P (fun ω => X ω ∩ S) (poissonIntensity S fun _ => c) := by
  have h := sharpnessP1_poisson_restrict_domain hX hS hSU
  have heq : poissonIntensity S f = poissonIntensity S (fun _ => c) := by
    unfold poissonIntensity
    apply withDensity_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem hS] with x hx
    rw [hf x hx]
  rwa [heq] at h

/-- Any Poisson cloud with the smooth sharpness density has constant intensity
on a measurable subset of the core or walls. -/
theorem sharpnessP1_smoothDensity_poisson_restrict {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set Plane} {U S : Set Plane} {ε η R D c : ℝ}
    (hε : 0 < ε) (hX : IsPoissonPointProcess P X
      (poissonIntensity U fun x => c * sharpnessP1_smoothDensity ε η R D x))
    (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hcore : S ⊆ sharpnessCore R ∪ sharpnessWallPlus D ∪ sharpnessWallMinus D) :
    IsPoissonPointProcess P (fun ω => X ω ∩ S) (poissonIntensity S fun _ => c) := by
  apply sharpnessP1_poisson_restrict_constant hX hS hSU
  intro x hx
  rw [sharpnessP1_smoothDensity_eq_one hε (hcore hx), mul_one]

end ParetoPeeling
