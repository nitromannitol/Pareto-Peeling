import ParetoPeeling.Proofs.Sec8.Thm81GrowthFinal
import ParetoPeeling.Proofs.Sec8.Thm81Support

/-! Counterexample to the stated higher-dimensional ℓ∞ convergence theorem. -/

namespace ParetoPeeling.Thm81

/-- The thin-domain profile and Poisson shell growth refute the stated
higher-dimensional ℓ∞ convergence assertion. -/
theorem not_thm81LInfConvergenceStmt : ¬ Thm81LInfConvergenceStmt.{0} :=
  not_thm81_of_viscosity_and_growth_steps thinDomainViscosityCenter_holds
    thinDomainPoissonGrowth_holds

end ParetoPeeling.Thm81
