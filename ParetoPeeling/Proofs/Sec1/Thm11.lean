import ParetoPeeling.Proofs.Sec1.Realization
import ParetoPeeling.Proofs.Sec3.LongestChain
import ParetoPeeling.Proofs.Sec4.BoundaryContinuity
import ParetoPeeling.Proofs.Sec4.Comparison
import ParetoPeeling.Proofs.Sec4.LInfEstimate
import ParetoPeeling.Steps.Sec4.Prop41
import ParetoPeeling.External.LongestChainBox

/-! # Theorem 1.1 (`theorem:pareto-convergence`) from four inputs

Assembly of Theorem 1.1 from
`thm11_of_steps` (`ParetoPeeling.Steps.Sec1.Thm11`), with every step proved so far discharged:

* the random model (`Thm11PoissonRealizationStep`) by `thm11PoissonRealizationStep`
  (`ParetoPeeling.Proofs.Sec1.Realization`), from Kingman's existence theorem for a finite, non-atomic mean measure,
  proved there (`poissonExistence`);
* Proposition 3.1 (`Prop31LongestChainStmt`, `prop:longest-chain-convergence`) by `prop31_of_input`
  (`ParetoPeeling.Proofs.Sec3.LongestChain`), from the External literature input `LongestChainBoxInput`
  ([Cal16, Theorem 3]) alone;
* Proposition 4.1 (`Prop41CompareToNDSStmt`, `prop:compare_to_nds`) by `prop41`
  (`ParetoPeeling.Steps.Sec4.Prop41`), from Theorem 2.1 (`Thm21DurierStmt`);
* Lemma 4.2 (`Lemma42LInfEstimateStmt`, the `L^∞` estimate) by `lemma42_of_prop41_prop31`
  (`ParetoPeeling.Proofs.Sec4.LInfEstimate`), from Propositions 4.1 and 3.1;
* Lemma 4.3 (`Lemma43BoundaryContinuityCorrectedStmt`, `lemma:boundary-continuity`, corrected form) by
  `lemma43Corrected_of_prop41_prop31` (`ParetoPeeling.Proofs.Sec4.BoundaryContinuity`), from Propositions 4.1 and 3.1;
* Lemma 4.4 (`Lemma44ComparisonStmt`, the comparison principle) by `lemma44_comparison`
  (`ParetoPeeling.Proofs.Sec4.Comparison`).

**The remaining hypotheses of `thm11_of_remaining`**:

* `LongestChainBoxInput`: the External literature input [Cal16, Theorem 3] (`ParetoPeeling.External.LongestChainBox`),
  the almost-sure asymptotics of the longest chain of a homogeneous Poisson process in a box.
* `Thm21DurierStmt`: Theorem 2.1 (`thm:cone_efficient`; cited from Durier-Michelot 1986 and Durier
  1987), proved in the library as `thm21`.
* `Prop43SubsolutionStmt`, `Prop44SupersolutionStmt`: Propositions 4.3 and 4.4 (`prop:subsolution`;
  `prop:supersolution`), `u^*` is a viscosity subsolution and `u_*` a viscosity supersolution of eq.
  `eq:eikonal` in `U` (Sections 5 and 6-7 of the paper). Proposition 4.4 is proved
  (`prop44_unconditional`); Proposition 4.3 is false in general (`prop43_false_unconditional`).
-/

namespace ParetoPeeling

universe u

/-- **Theorem 1.1** (`theorem:pareto-convergence`) from the inputs not
discharged here: the literature input [Cal16, Theorem 3] (`LongestChainBoxInput`), Theorem 2.1
(`Thm21DurierStmt`) and Propositions 4.3 and 4.4. The random model (`thm11PoissonRealizationStep`),
Proposition 3.1 (`prop31_of_input`), Proposition 4.1 (`prop41`), Lemma 4.2 (`lemma42_of_prop41_prop31`), Lemma 4.3
in its corrected form (`lemma43Corrected_of_prop41_prop31`) and Lemma 4.4 (`lemma44_comparison`) are discharged. -/
theorem thm11_of_remaining (hI : LongestChainBoxInput) (hdur : Thm21DurierStmt)
    (hP43 : Prop43SubsolutionStmt.{u}) (hP44 : Prop44SupersolutionStmt.{u}) :
    Thm11ParetoConvergenceStmt.{u} :=
  thm11_of_steps thm11PoissonRealizationStep
    (lemma42_of_prop41_prop31 (prop41 hdur) (prop31_of_input hI))
    (lemma43Corrected_of_prop41_prop31 (prop41 hdur) (prop31_of_input hI)) hP43 hP44 lemma44_comparison

end ParetoPeeling
