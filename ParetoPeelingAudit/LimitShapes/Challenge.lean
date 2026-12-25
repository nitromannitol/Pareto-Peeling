import ParetoPeelingAudit.LimitShapes.CorollaryVocabulary
import ParetoPeelingAudit.LimitShapes.HigherDimVocabulary

/-!
# Limit shapes for Pareto peeling

The corrected planar Theorem 1.1 of the paper gives the
least finite-witness viscosity supersolution and almost sure uniform convergence
of the rescaled Poisson peeling heights. Corollaries 1.1 and 1.2 are stated as in the paper,
and Corollary 1.3 in its corrected form. The replacement of Theorem 8.1 also
constructs normalized cone-chain shape functions and their Hamiltonian.

This file and the vocabulary modules import only Mathlib.
-/

universe u

namespace ParetoPeelingAudit

/-- The corrected Theorem 1.1, including the least-member characterization. -/
theorem planar_limit : ParetoPeeling.Thm11GeneralStmt.{u} := by
  sorry

/-- Corollary 1.1: if the unit ball is strictly convex, the rescaled heights tend to infinity
locally uniformly, almost surely. -/
theorem strictly_convex_divergence : ParetoPeeling.Cor11ConvexPeelingStmt.{u} := by
  sorry

/-- Corollary 1.2: a norm and a Pareto efficient set that are not compatible, for which the rescaled
heights almost surely have no uniform limit that is continuous on the closure. -/
theorem compatibility_counterexample : ParetoPeeling.Cor12CompatibleCounterexampleStmt.{u} := by
  sorry

/-- Corollary 1.3 in its corrected form: whenever the heights converge to the unique Dirichlet solution,
the peels converge in the Hausdorff metric at every level at which the closed superlevel set is the
closure of the open one. -/
theorem level_set_convergence {φ : ParetoPeeling.PlanarNorm} {U : Set ParetoPeeling.Plane}
    {f : ParetoPeeling.Plane → ℝ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : ParetoPeeling.IsParetoEfficient φ U) (hf : ParetoPeeling.IsAdmissibleDensity U f)
    (h : ParetoPeeling.Thm11ConclusionFor.{u} φ U f) : ParetoPeeling.Cor13CorrectedFor.{u} φ U f := by
  sorry

/-- Corollary 1.3 in its corrected form for norms with one opposite pair of facets. -/
theorem level_set_convergence_one_pair {φ : ParetoPeeling.PlanarNorm} {U : Set ParetoPeeling.Plane}
    {f : ParetoPeeling.Plane → ℝ} (hφ : φ.HasBoundaryFacet)
    (hpair : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hPE : ParetoPeeling.IsParetoEfficient φ U)
    (hcomp : ParetoPeeling.IsCompatible φ U) (hf : ParetoPeeling.IsAdmissibleDensity U f) :
    ParetoPeeling.Cor13CorrectedFor.{u} φ U f := by
  sorry

/-- Corollary 1.3 in its corrected form for constant density on a nonempty convex domain. -/
theorem level_set_convergence_constant_convex {φ : ParetoPeeling.PlanarNorm}
    {U : Set ParetoPeeling.Plane} {f : ParetoPeeling.Plane → ℝ} (hφ : φ.HasBoundaryFacet)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : ParetoPeeling.IsParetoEfficient φ U)
    (hcomp : ParetoPeeling.IsCompatible φ U) (hf : ParetoPeeling.IsAdmissibleDensity U f)
    (hne : U.Nonempty) (hcv : Convex ℝ U) (hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) :
    ParetoPeeling.Cor13CorrectedFor.{u} φ U f := by
  sorry

/-- The replacement of Theorem 8.1, including the cone-chain normalization. -/
theorem higher_dimensional_limit : ParetoPeeling.HigherDim.Thm81ReplacementStmt.{u} := by
  sorry

end ParetoPeelingAudit
