import ParetoPeeling.Steps.Thm81.LimitPairAssembly
import ParetoPeeling.Steps.Thm81.ComparisonAssembly

/-! Uniform convergence from the viscosity estimates and comparison. -/

open Set Filter MeasureTheory ProbabilityTheory Topology

namespace ParetoPeeling.HigherDim

/-- The two viscosity estimates imply uniform convergence to the least
finite-witness supersolution on the compact domain closure. -/
theorem poisson_ae_uniform_convergence_of_viscosity_estimates {d : ℕ} (hd : 2 ≤ d)
    (g : (Fin d × Bool) → Space d → ℝ) (hg : HasNormalizedConeShapes g)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U) (V : Space d → ℝ)
    (hV : IsPeelingSupersolution (chainHamiltonian g) U V)
    (hleast : ∀ b, IsPeelingSupersolution (chainHamiltonian g) U b → ∀ x, V x ≤ b x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    (hvisc : ∀ᵐ ω ∂P, IsViscositySupersolution (chainHamiltonian g) 1 U
      (fun x => (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal))
    (hgap : ∀ᵐ ω ∂P, ConeGapUpperTest g U
      (fun x => (upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal)) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun n => rescaledHeight linfNorm n (X n ω)) V atTop (closure U) := by
  obtain ⟨C, hC, hreal⟩ := poisson_exists_ae_real_peeling_limits_with_boundary hd hU hbd hEff X hX
  have hpair := poisson_ae_comparison_pair_of_viscosity_estimates hd g hU hbd hEff X hX hvisc hgap
  filter_upwards [hreal, hpair] with ω hr hp
  let u := fun n => rescaledHeight linfNorm n (X n ω)
  let c := fun x => (lowerHalfRelaxedLimit u x).toReal
  let a := fun x => (upperHalfRelaxedLimit u x).toReal
  have hc : ∀ x, (c x : EReal) = lowerHalfRelaxedLimit u x := hr.1
  have ha : ∀ x, (a x : EReal) = upperHalfRelaxedLimit u x := hr.2.1
  obtain ⟨hausc, habdd, hann, hazero, hca, hcS, hgap'⟩ := hp
  have hav : ∀ x, a x ≤ V x :=
    thm81CompCore d hd g hg (thm81ConeBoundaryVanishing_holds d hd g hg)
      (thm81HamiltonianStep_holds d hd g hg) U hU hbd hEff a hausc habdd hann hazero hgap' V hV
  have hvc := hleast c hcS
  have hac : ∀ x, a x = V x ∧ c x = V x := by
    intro x
    have h1 := hav x
    have h2 := hvc x
    have h3 := hca x
    exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm (h3.trans h1) h2⟩
  apply tendstoUniformlyOn_of_halfRelaxedLimit_eq (hbd.isCompact_closure)
  · intro x hx
    rw [← ha x, (hac x).1]
  · intro x hx
    rw [← hc x, (hac x).2]

end ParetoPeeling.HigherDim
