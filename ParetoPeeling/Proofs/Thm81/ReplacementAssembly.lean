import ParetoPeeling.Proofs.Thm81.ConvergenceReduction
import ParetoPeeling.Steps.Thm81.LimitPairViscosity
import ParetoPeeling.Steps.Thm81.LimitPairAssembly
import ParetoPeeling.Steps.Thm81.BoundaryRealLimits
import ParetoPeeling.Steps.Thm81.DualConeInterior
import ParetoPeeling.Steps.Thm81.ConeGeneratorBasis
import ParetoPeeling.Steps.Thm81.PoissonVolumeExistence
import ParetoPeeling.Steps.Thm81.Reduction
import ParetoPeeling.Steps.Thm81.ComparisonSteps
import ParetoPeeling.Proofs.Thm81.CompCore
import ParetoPeeling.Statements.Thm81Replacement

/-! # Theorem 8.1 replacement: assembly from the two probabilistic inputs

The hypotheses of this file are the two almost-sure viscosity inputs of
`Steps/Thm81/LimitPairViscosity.lean`: `Thm81LowerViscosityAE` (A) and `Thm81ConeGapAE` (B). They
are proved in `LowerViscosityAssembly.lean` and `ConeGapAEFinal.lean`.
The shape step `thm81ShapeStep_holds`, the Hamiltonian step `thm81HamiltonianStep_holds`, the cone
boundary vanishing `thm81ConeBoundaryVanishing_holds` and the comparison core `thm81CompCore` are
proved with no hypotheses. Given (A) and (B), the almost-sure comparison pair holds, which gives the
convergence step through `thm81Convergence_of_limitPairAE`, and the deterministic pair gives the
comparison step through `thm81Comparison_of_parts`. -/

open MeasureTheory Filter Set

namespace ParetoPeeling.HigherDim

universe u

/-- The almost-sure comparison pair follows from the two almost-sure viscosity inputs. -/
theorem thm81CompLimitPairAE_of_viscosity (hA : Thm81LowerViscosityAE.{u})
    (hB : Thm81ConeGapAE.{u}) : Thm81CompLimitPairAE.{u} := by
  intro d hd g hg U hU hbd hEff Ω _ P _ X hX
  have hvisc := hA d hd g hg U hU hbd hEff Ω P X hX
  have hgap := hB d hd g hg U hU hbd hEff Ω P X hX
  have hpair := poisson_ae_comparison_pair_of_viscosity_estimates hd g hU hbd hEff X hX hvisc hgap
  obtain ⟨_, _, hreal⟩ := poisson_exists_ae_real_peeling_limits_with_boundary hd hU hbd hEff X hX
  filter_upwards [hpair, hreal] with ω hp hq
  obtain ⟨hcEq, haEq, _⟩ := hq
  obtain ⟨hausc, hbdd, hnn, hzero, hca, hcS, hgapC⟩ := hp
  exact ⟨fun x => (upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal,
    fun x => (lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x).toReal,
    haEq, hcEq, hausc, hbdd, hnn, hzero, hca, hcS, hgapC⟩

/-- Theorem 8.1 replacement, with the two open probabilistic inputs (A) and (B) as the only
hypotheses. The comparison step uses `thm81Comparison_of_parts` with the deterministic pair
`thm81CompLimitPair_of_viscosity`; the convergence step uses `thm81Convergence_of_limitPairAE`
with the almost-sure pair. -/
theorem thm81Replacement_of_named_steps (hA : Thm81LowerViscosityAE.{u})
    (hB : Thm81ConeGapAE.{u}) : Thm81ReplacementStmt.{u} :=
  thm81Replacement_of_steps thm81ShapeStep_holds thm81HamiltonianStep_holds
    (thm81Comparison_of_parts thm81HamiltonianStep_holds thm81ConeBoundaryVanishing_holds
      (thm81CompLimitPair_of_viscosity hA hB) thm81CompCore)
    (thm81Convergence_of_limitPairAE thm81HamiltonianStep_holds thm81ConeBoundaryVanishing_holds
      (thm81CompLimitPairAE_of_viscosity hA hB))

end ParetoPeeling.HigherDim
