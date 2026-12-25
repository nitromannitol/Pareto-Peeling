import ParetoPeeling.Assembly.Unconditional
import ParetoPeeling.Assembly.UnconditionalCorrected
import ParetoPeeling.Proofs.Thm81.ReplacementFinal

/-! The statements of the challenge follow from the unconditional library proofs. -/

universe u

namespace ParetoPeelingAudit

/-- The corrected Theorem 1.1, including the least-member characterization. -/
theorem planar_limit : ParetoPeeling.Thm11GeneralStmt.{u} :=
  ParetoPeeling.thm11General_unconditional

/-- Corollary 1.1: if the unit ball is strictly convex, the rescaled heights tend to infinity
locally uniformly, almost surely. -/
theorem strictly_convex_divergence : ParetoPeeling.Cor11ConvexPeelingStmt.{u} :=
  ParetoPeeling.cor11_unconditional

/-- Corollary 1.2: a norm and a Pareto efficient set that are not compatible, for which the rescaled
heights almost surely have no uniform limit that is continuous on the closure. -/
theorem compatibility_counterexample : ParetoPeeling.Cor12CompatibleCounterexampleStmt.{u} :=
  ParetoPeeling.cor12_unconditional

/-- Corollary 1.3 in its corrected form: whenever the heights converge to the unique Dirichlet solution,
the peels converge in the Hausdorff metric at every level at which the closed superlevel set is the
closure of the open one. -/
theorem level_set_convergence {φ : ParetoPeeling.PlanarNorm} {U : Set ParetoPeeling.Plane}
    {f : ParetoPeeling.Plane → ℝ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : ParetoPeeling.IsParetoEfficient φ U) (hf : ParetoPeeling.IsAdmissibleDensity U f)
    (h : ParetoPeeling.Thm11ConclusionFor.{u} φ U f) : ParetoPeeling.Cor13CorrectedFor.{u} φ U f :=
  ParetoPeeling.cor13Corrected_of_conclusion_final hU hUb hPE hf h

/-- Corollary 1.3 in its corrected form for norms with one opposite pair of facets. -/
theorem level_set_convergence_one_pair {φ : ParetoPeeling.PlanarNorm} {U : Set ParetoPeeling.Plane}
    {f : ParetoPeeling.Plane → ℝ} (hφ : φ.HasBoundaryFacet)
    (hpair : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hPE : ParetoPeeling.IsParetoEfficient φ U)
    (hcomp : ParetoPeeling.IsCompatible φ U) (hf : ParetoPeeling.IsAdmissibleDensity U f) :
    ParetoPeeling.Cor13CorrectedFor.{u} φ U f :=
  ParetoPeeling.cor13CorrectedFor_onePair_unconditional hφ hpair hU hUb hPE hcomp hf

/-- Corollary 1.3 in its corrected form for constant density on a nonempty convex domain. -/
theorem level_set_convergence_constant_convex {φ : ParetoPeeling.PlanarNorm}
    {U : Set ParetoPeeling.Plane} {f : ParetoPeeling.Plane → ℝ} (hφ : φ.HasBoundaryFacet)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : ParetoPeeling.IsParetoEfficient φ U)
    (hcomp : ParetoPeeling.IsCompatible φ U) (hf : ParetoPeeling.IsAdmissibleDensity U f)
    (hne : U.Nonempty) (hcv : Convex ℝ U) (hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) :
    ParetoPeeling.Cor13CorrectedFor.{u} φ U f :=
  ParetoPeeling.cor13CorrectedFor_constantConvex_unconditional hφ hU hUb hPE hcomp hf hne hcv hc

/-- The replacement of Theorem 8.1, including the cone-chain normalization. -/
theorem higher_dimensional_limit : ParetoPeeling.HigherDim.Thm81ReplacementStmt.{u} :=
  ParetoPeeling.HigherDim.thm81Replacement_unconditional

end ParetoPeelingAudit
