import ParetoPeeling.Assembly.Coincidence
import ParetoPeeling.Assembly.Unconditional
import ParetoPeeling.Proofs.Corrected.BLocalTheorem
import ParetoPeeling.Proofs.Corrected.CornerV2Theorems
import ParetoPeeling.Proofs.Corrected.SharpnessP1TheoremL

/-! # Corrected Theorem 1.1 family without literature-input hypotheses

The proved planar input `longestChainBoxInput_holds` supplies the hypothesis `LongestChainBoxInput` in the
coincidence cases of the corrected Theorem 1.1 (Theorems Q, I, A, H, R, J, B), the sharpness Theorems K and L,
the corrected Corollary 1.3 on the classes Q, I, A, H, the identification of the least supersolution with a
Dirichlet solution (`ParetoPeeling.Assembly.Coincidence`), and the corner-indexed statements
(`ParetoPeeling.Proofs.Corrected.CornerV2Theorems`). Each theorem below is the corresponding theorem with
that hypothesis applied to the proved input.
-/

open Set

namespace ParetoPeeling

universe u

/-! ## Identification of the limit -/

/-- Theorem Q, identification of the limit with a Dirichlet solution with convex superlevel sets. -/
theorem thm11QuasiconcaveIdentified_unconditional : Thm11QuasiconcaveIdentifiedStmt.{u} :=
  thm11QuasiconcaveIdentified_final longestChainBoxInput_holds

/-- Theorem I, identification of the limit with a locally semiconcave Dirichlet solution. -/
theorem thm11Identified_unconditional : Thm11IdentifiedStmt.{u} :=
  thm11Identified_final longestChainBoxInput_holds

/-! ## Corrected Corollary 1.3 -/

/-- The corrected Corollary 1.3 in the quasiconcave class of Theorem Q. -/
theorem cor13CorrectedWith_quasiconcave_unconditional {φ : PlanarNorm} {U : Set Plane}
    {f w : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Cor13CorrectedWith.{u} φ U f w :=
  cor13CorrectedWith_quasiconcave_final longestChainBoxInput_holds hφ hU hUb hPE hcomp hf hw hconv

/-- The corrected Corollary 1.3 in the locally semiconcave class of Theorem I. -/
theorem cor13CorrectedWith_identified_unconditional {φ : PlanarNorm} {U : Set Plane}
    {f w : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w) (hsc : IsLocallySemiconcaveOn U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Cor13CorrectedWith.{u} φ U f w :=
  cor13CorrectedWith_identified_final longestChainBoxInput_holds hφ hU hUb hPE hcomp hf hw hsc hconv

/-- The corrected Corollary 1.3 for constant density on a nonempty convex domain. -/
theorem cor13CorrectedFor_constantConvex_unconditional {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hne : U.Nonempty) (hcv : Convex ℝ U) (hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) :
    Cor13CorrectedFor.{u} φ U f :=
  cor13CorrectedFor_constantConvex_final longestChainBoxInput_holds hφ hU hUb hPE hcomp hf hne hcv hc

/-- The corrected Corollary 1.3 for norms whose corner set is one opposite pair. -/
theorem cor13CorrectedFor_onePair_unconditional {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hpair : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p})
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U)
    (hf : IsAdmissibleDensity U f) : Cor13CorrectedFor.{u} φ U f :=
  cor13CorrectedFor_onePair_final longestChainBoxInput_holds hφ hpair hU hUb hPE hcomp hf

/-! ## Coincidence cases -/

/-- Theorem A, constant density on a convex domain. -/
theorem thm11ConstantConvex_unconditional : Thm11ConstantConvexStmt.{u} :=
  thm11ConstantConvex_final longestChainBoxInput_holds

/-- Theorem H, norms with one opposite pair of facets. -/
theorem thm11OnePair_unconditional : Thm11OnePairStmt.{u} :=
  thm11OnePair_final longestChainBoxInput_holds

/-- Theorem R, convex inverse square-root density on a convex domain. -/
theorem thm11InverseRootConvex_unconditional : Thm11InverseRootConvexStmt.{u} :=
  thm11InverseRootConvex_final longestChainBoxInput_holds

/-- Theorem J, densities that are functions of the support envelope. -/
theorem thm11LevelDensity_unconditional : Thm11LevelDensityStmt.{u} :=
  thm11LevelDensity_final longestChainBoxInput_holds

/-- Theorem B, product densities with global factors. -/
theorem thm11ProductDensity_unconditional : Thm11ProductDensityStmt.{u} :=
  thm11ProductDensity_final longestChainBoxInput_holds

/-- Theorem B, product densities with local factors. -/
theorem thm11ProductDensityLocal_unconditional : Thm11ProductDensityLocalStmt.{u} :=
  thm11ProductDensityLocal longestChainBoxInput_holds

/-! ## Sharpness -/

/-- Theorem K, the characterization of norms for which the Dirichlet conclusion always holds. -/
theorem thm11SharpnessK_unconditional : Thm11SharpnessKStmt.{u} :=
  thm11SharpnessK_final longestChainBoxInput_holds

/-- Theorem L, the constant-density failure for norms with two pairs of facets. -/
theorem thm11SharpnessL_unconditional : Thm11SharpnessLStmt.{u} :=
  thm11SharpnessL longestChainBoxInput_holds

/-! ## The least supersolution and Dirichlet solutions -/

/-- The least supersolution of Theorem 1.1 agrees on the closure with every Dirichlet solution for
which the printed convergence conclusion holds. -/
theorem least_supersolution_eqOn_of_dirichlet_convergence_unconditional
    {φ : PlanarNorm} {U : Set Plane} {f w : Plane → ℝ}
    (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : Thm11ConclusionWith.{0} φ U f w) :
    ∃ V, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧ EqOn V w (closure U) :=
  least_supersolution_eqOn_of_dirichlet_convergence longestChainBoxInput_holds hφ hU hUb hPE hcomp hf hw

/-- The least supersolution of Theorem 1.1 is a Dirichlet solution for norms with one opposite pair
of facets. -/
theorem least_supersolution_eqOn_one_pair_unconditional
    {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    (hφ : φ.HasBoundaryFacet) (hpair : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p})
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U)
    (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f) :
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ EqOn V w (closure U) :=
  least_supersolution_eqOn_one_pair longestChainBoxInput_holds hφ hpair hU hUb hPE hcomp hf

/-- The least supersolution of Theorem 1.1 is a Dirichlet solution for constant density on a convex
domain. -/
theorem least_supersolution_eqOn_constant_convex_unconditional
    {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hne : U.Nonempty) (hconv : Convex ℝ U) (hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) :
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ EqOn V w (closure U) :=
  least_supersolution_eqOn_constant_convex longestChainBoxInput_holds hφ hU hUb hPE hcomp hf hne hconv hc

/-- The least supersolution of Theorem 1.1 is a Dirichlet solution for convex inverse square-root
density on a convex domain. -/
theorem least_supersolution_eqOn_inverse_root_convex_unconditional
    {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    (hφ : φ.HasBoundaryFacet) (hne : U.Nonempty) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (hcomp : IsCompatible φ U)
    (hf : IsAdmissibleDensity U f) (hinv : ConvexOn ℝ U (fun x => (Real.sqrt (f x))⁻¹)) :
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ EqOn V w (closure U) :=
  least_supersolution_eqOn_inverse_root_convex longestChainBoxInput_holds hφ hne hU hUb hconv hcomp hf
    hinv

/-! ## Corner-indexed statements -/

/-- Theorem 1.1 in corner-indexed form. -/
theorem thm11GeneralV2_unconditional : Thm11GeneralStmtV2.{u} :=
  thm11GeneralV2 longestChainBoxInput_holds

/-- Theorem R in corner-indexed form. -/
theorem thm11InverseRootConvexV2_unconditional : Thm11InverseRootConvexStmtV2.{u} :=
  thm11InverseRootConvexV2 longestChainBoxInput_holds

/-- Theorem J in corner-indexed form. -/
theorem thm11LevelDensityV2_unconditional : Thm11LevelDensityStmtV2.{u} :=
  thm11LevelDensityV2 longestChainBoxInput_holds

/-- Theorem B with local factors in corner-indexed form. -/
theorem thm11ProductDensityLocalV2_unconditional : Thm11ProductDensityLocalStmtV2.{u} :=
  thm11ProductDensityLocalV2 longestChainBoxInput_holds

/-- Theorem A in corner-indexed form. -/
theorem thm11ConstantConvexV2_unconditional : Thm11ConstantConvexStmtV2.{u} :=
  thm11ConstantConvexV2 longestChainBoxInput_holds

/-- Theorem H in corner-indexed form. -/
theorem thm11OnePairV2_unconditional : Thm11OnePairStmtV2.{u} :=
  thm11OnePairV2 longestChainBoxInput_holds

/-- Theorem K in corner-indexed form. -/
theorem thm11SharpnessKV2_unconditional : Thm11SharpnessKStmtV2.{u} :=
  thm11SharpnessKV2 longestChainBoxInput_holds

/-- Theorem L in corner-indexed form. -/
theorem thm11SharpnessLV2_unconditional : Thm11SharpnessLStmtV2.{u} :=
  thm11SharpnessLV2 longestChainBoxInput_holds

end ParetoPeeling
