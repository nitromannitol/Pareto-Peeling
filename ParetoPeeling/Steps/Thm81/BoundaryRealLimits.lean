import ParetoPeeling.Steps.Thm81.BoundaryPeelingLimits
import ParetoPeeling.Steps.Thm81.RealPeelingLimits

/-! Real half-relaxed peeling limits and their boundary values. -/

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- On one probability-one event the real half-relaxed limits have the
continuity, ordering, positivity, finite-witness, and boundary properties
needed for the viscosity comparison argument. -/
theorem poisson_exists_ae_real_peeling_limits_with_boundary {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P,
      let u := fun n => rescaledHeight linfNorm n (X n ω)
      let c := fun x => (lowerHalfRelaxedLimit u x).toReal
      let a := fun x => (upperHalfRelaxedLimit u x).toReal
      (∀ x, (c x : EReal) = lowerHalfRelaxedLimit u x) ∧
      (∀ x, (a x : EReal) = upperHalfRelaxedLimit u x) ∧
      LowerSemicontinuous c ∧ UpperSemicontinuous a ∧
      (∀ x, 0 ≤ c x) ∧ (∀ x, c x ≤ a x) ∧ (∀ x, a x ≤ C) ∧
      (∀ x ∈ U, 0 < c x) ∧ HasFiniteWitnessProperty c ∧
      (∀ x ∉ U, a x = 0 ∧ c x = 0) := by
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨C, hC, he⟩ := poisson_exists_ae_real_peeling_limits i true hU hbd X hX
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, poisson_ae_peeling_halfRelaxedLimits_eq_zero_outside hd hU hbd hEff X hX] with ω hreal hzero
  refine ⟨hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2.1,
    hreal.2.2.2.2.1, hreal.2.2.2.2.2.1, hreal.2.2.2.2.2.2.1,
    hreal.2.2.2.2.2.2.2.1, hreal.2.2.2.2.2.2.2.2, ?_⟩
  intro x hx
  obtain ⟨ha, hc⟩ := hzero x hx
  simp only [ha, hc, EReal.toReal_zero, and_self]

end ParetoPeeling.HigherDim
