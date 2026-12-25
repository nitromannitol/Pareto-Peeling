import ParetoPeeling.Steps.Thm81.DualConeInterior
import ParetoPeeling.Proofs.Thm81.CompCore

/-! Assembly of viscosity comparison from the half-relaxed limit pair. -/

namespace ParetoPeeling.HigherDim

/-- The probabilistic half-relaxed limit pair supplies the remaining input for
the comparison step. -/
theorem thm81Comparison_of_limitPair (hpair : Thm81CompLimitPair) :
    Thm81ComparisonStep :=
  thm81Comparison_of_parts thm81HamiltonianStep_holds
    thm81ConeBoundaryVanishing_holds hpair thm81CompCore

end ParetoPeeling.HigherDim
