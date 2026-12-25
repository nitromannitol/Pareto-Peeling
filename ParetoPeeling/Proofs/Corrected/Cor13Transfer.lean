import ParetoPeeling.Steps.Corrected.Cor13Transfer
import ParetoPeeling.Proofs.Sec1.LevelSet
import ParetoPeeling.Steps.Corrected.GeneralIdentification
import ParetoPeeling.Proofs.Corrected.ConstantConvex
import ParetoPeeling.Proofs.Corrected.OnePairConvergence

/-! # Corollary 1.3, corrected, on the data classes where Theorem 1.1 is proved

`cor13Corrected_of_conclusion` proves the corrected conclusion of Corollary 1.3 (`cor:level-set`)
from the conclusion of Theorem 1.1 for the same data,
with the proved steps `cor13LevelSetSolutionStep` and `cor13HausdorffStep`. The corollaries apply it to the four data
classes on which the conclusion of Theorem 1.1 is proved, each under the external input `LongestChainBoxInput`:
* Theorem Q (`thm11QuasiconcaveIdentified`): a Dirichlet solution `w` with convex positive superlevel sets in `Ū`;
* Theorem I (`thm11Identified`): as Q, with `w` moreover locally semiconcave in `U`;
* Theorem A (`thm11ConstantConvex`): constant density on a nonempty convex domain;
* Theorem H (`thm11OnePair`): norms whose corner set is one opposite pair.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- **Corollary 1.3, corrected, from the conclusion of Theorem 1.1 for fixed data** (limit named). -/
theorem cor13CorrectedWith_of_conclusionWith {φ : PlanarNorm} {U : Set Plane} {f ū : Plane → ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hf : IsAdmissibleDensity U f)
    (h : Thm11ConclusionWith.{u} φ U f ū) : Cor13CorrectedWith.{u} φ U f ū :=
  cor13CorrectedWith_of_conclusionWith_of_steps cor13LevelSetSolutionStep cor13HausdorffStep hU hUb hPE hf h

/-- **Corollary 1.3, corrected, from the conclusion of Theorem 1.1 for fixed data** `(φ, U, f)`, under the
hypotheses of Theorem 1.1 (`HasBoundaryFacet` and compatibility are not used). -/
theorem cor13Corrected_of_conclusion {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hf : IsAdmissibleDensity U f)
    (h : Thm11ConclusionFor.{u} φ U f) : Cor13CorrectedFor.{u} φ U f :=
  cor13CorrectedFor_of_conclusionFor_of_steps cor13LevelSetSolutionStep cor13HausdorffStep hU hUb hPE hf h

/-- **Theorem Q gives the conclusion of Theorem 1.1** with limit `w`: a Dirichlet solution with convex positive
superlevel sets in `Ū`. -/
theorem thm11ConclusionWith_quasiconcave (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f w : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Thm11ConclusionWith.{u} φ U f w := by
  obtain ⟨-, -, -, -, -, -, huniq, hlim⟩ :=
    thm11QuasiconcaveIdentified.{u} hI φ U f w hφ hU hUb hPE hcomp hf hw hconv
  exact ⟨hw, huniq, hlim⟩

/-- **Corollary 1.3, corrected, in the quasiconcave class (Theorem Q)**, for the Dirichlet solution `w` itself. -/
theorem cor13CorrectedWith_quasiconcave (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f w : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Cor13CorrectedWith.{u} φ U f w :=
  cor13CorrectedWith_of_conclusionWith hU hUb hPE hf
    (thm11ConclusionWith_quasiconcave hI hφ hU hUb hPE hcomp hf hw hconv)

/-- **Theorem I gives the conclusion of Theorem 1.1** with limit `w`: a locally semiconcave Dirichlet solution with
convex positive superlevel sets in `Ū`. -/
theorem thm11ConclusionWith_identified (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f w : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w) (hsc : IsLocallySemiconcaveOn U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Thm11ConclusionWith.{u} φ U f w := by
  obtain ⟨-, -, -, -, -, -, huniq, hlim⟩ :=
    thm11Identified.{u} hI φ U f w hφ hU hUb hPE hcomp hf hw hsc hconv
  exact ⟨hw, huniq, hlim⟩

/-- **Corollary 1.3, corrected, in the locally semiconcave class (Theorem I)**, for the Dirichlet solution `w`
itself. -/
theorem cor13CorrectedWith_identified (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f w : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w) (hsc : IsLocallySemiconcaveOn U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    Cor13CorrectedWith.{u} φ U f w :=
  cor13CorrectedWith_of_conclusionWith hU hUb hPE hf
    (thm11ConclusionWith_identified hI hφ hU hUb hPE hcomp hf hw hsc hconv)

/-- **Theorem A gives the conclusion of Theorem 1.1**: constant density on a nonempty convex domain. -/
theorem thm11ConclusionFor_constantConvex (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hne : U.Nonempty) (hcv : Convex ℝ U) (hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) :
    Thm11ConclusionFor.{u} φ U f :=
  thm11ConstantConvex.{u} hI φ U f hφ hU hUb hPE hcomp hf hne hcv hc

/-- **Corollary 1.3, corrected, for constant density on a nonempty convex domain (Theorem A).** -/
theorem cor13CorrectedFor_constantConvex (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hne : U.Nonempty) (hcv : Convex ℝ U) (hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) :
    Cor13CorrectedFor.{u} φ U f :=
  cor13Corrected_of_conclusion hU hUb hPE hf
    (thm11ConclusionFor_constantConvex hI hφ hU hUb hPE hcomp hf hne hcv hc)

/-- **Theorem H gives the conclusion of Theorem 1.1**: norms whose corner set is one opposite pair. -/
theorem thm11ConclusionFor_onePair (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hpair : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p})
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U)
    (hf : IsAdmissibleDensity U f) : Thm11ConclusionFor.{u} φ U f :=
  thm11OnePair.{u} hI φ U f hφ hpair hU hUb hPE hcomp hf

/-- **Corollary 1.3, corrected, for norms whose corner set is one opposite pair (Theorem H).** -/
theorem cor13CorrectedFor_onePair (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet) (hpair : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p})
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U)
    (hf : IsAdmissibleDensity U f) : Cor13CorrectedFor.{u} φ U f :=
  cor13Corrected_of_conclusion hU hUb hPE hf (thm11ConclusionFor_onePair hI hφ hpair hU hUb hPE hcomp hf)

end ParetoPeeling
