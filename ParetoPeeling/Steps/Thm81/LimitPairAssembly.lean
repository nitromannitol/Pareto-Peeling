import ParetoPeeling.Steps.Thm81.BoundaryRealLimits
import ParetoPeeling.Steps.Thm81.ComparisonSteps

/-! Assembly of a comparison pair from the two viscosity estimates. -/

open Set Filter MeasureTheory ProbabilityTheory Topology

namespace ParetoPeeling.HigherDim

/-- The boundary and finite-witness estimates reduce construction of the
comparison pair to the two viscosity estimates for the half-relaxed limits. -/
theorem poisson_ae_comparison_pair_of_viscosity_estimates {d : ℕ} (hd : 2 ≤ d)
    (g : (Fin d × Bool) → Space d → ℝ)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    (hvisc : ∀ᵐ ω ∂P, IsViscositySupersolution (chainHamiltonian g) 1 U
      (fun x => (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal))
    (hgap : ∀ᵐ ω ∂P, ConeGapUpperTest g U
      (fun x => (upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal)) :
    ∀ᵐ ω ∂P,
      let u := fun n => rescaledHeight linfNorm n (X n ω)
      let c := fun x => (lowerHalfRelaxedLimit u x).toReal
      let a := fun x => (upperHalfRelaxedLimit u x).toReal
      UpperSemicontinuous a ∧ (∃ C, ∀ x, a x ≤ C) ∧ (∀ x, 0 ≤ a x) ∧
      (∀ x ∉ U, a x = 0) ∧ (∀ x, c x ≤ a x) ∧
      IsPeelingSupersolution (chainHamiltonian g) U c ∧ ConeGapUpperTest g U a := by
  obtain ⟨C, hC, hlimits⟩ := poisson_exists_ae_real_peeling_limits_with_boundary hd hU hbd hEff X hX
  filter_upwards [hlimits, hvisc, hgap] with ω h hv hg
  obtain ⟨_, _, hlsc, husc, hnonneg, hle, hbound, _, hfw, hzero⟩ := h
  refine ⟨husc, ⟨C, hbound⟩, fun x => (hnonneg x).trans (hle x),
    fun x hx => (hzero x hx).1, hle, ?_, hg⟩
  refine ⟨⟨C, fun x => (hle x).trans (hbound x)⟩, hnonneg, hlsc,
    (fun x hx => (hzero x hx).2), hv, hfw⟩

end ParetoPeeling.HigherDim
