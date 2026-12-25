import ParetoPeeling.Assembly.Main
import ParetoPeeling.Proofs.Corrected.SharpnessP1TheoremK
import ParetoPeeling.Steps.Corrected.GeneralCorollariesViscosity

/-! # Identification of the least supersolution with a Dirichlet solution -/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- The least supersolution coincides with the printed Dirichlet solution in
any case where the printed convergence conclusion holds. In particular this
applies to the hypotheses of A, H, R, J and B; Q and I give direct
identifications. The finite-witness property is part of the supersolution class.
The conclusion uses `LongestChainBoxInput`. -/
theorem least_supersolution_eqOn_of_dirichlet_convergence
    (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane} {f w : Plane → ℝ}
    (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hw : Thm11ConclusionWith.{0} φ U f w) :
    ∃ V, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧ EqOn V w (closure U) := by
  obtain ⟨V, hmem, hleast, hcont, hpos, hlimit⟩ :=
    thm11General_final.{0} hI φ U f hφ hU hUb hPE hcomp hf
  obtain ⟨Ω, _, P, _, X, hX⟩ := thm11PoissonRealizationStep.{0} U f hU hUb hf
  haveI : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hV, hw⟩ := ((hlimit Ω P X hX).and (hw.2.2 Ω P X hX)).exists
  refine ⟨V, hmem, hleast, hcont, hpos, ?_⟩
  intro x hx
  exact tendsto_nhds_unique (hV.tendsto_at hx) (hw.tendsto_at hx)

/-- For a norm with one opposite pair of facets, the least finite-witness
supersolution agrees on the closure with a Dirichlet solution. This uses
`LongestChainBoxInput`. -/
theorem least_supersolution_eqOn_one_pair
    (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    (hφ : φ.HasBoundaryFacet) (hpair : ∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p})
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U)
    (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f) :
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ EqOn V w (closure U) := by
  obtain ⟨w, hw⟩ := thm11OnePair_final.{0} hI φ U f hφ hpair hU hUb hPE hcomp hf
  obtain ⟨V, hmem, hleast, _, _, heq⟩ :=
    least_supersolution_eqOn_of_dirichlet_convergence hI hφ hU hUb hPE hcomp hf hw
  exact ⟨V, w, hmem, hleast, hw.1, heq⟩

/-- On a nonempty convex domain with constant positive density, the least
finite-witness supersolution agrees with a Dirichlet solution on the closure.
This uses `LongestChainBoxInput`. -/
theorem least_supersolution_eqOn_constant_convex
    (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    (hφ : φ.HasBoundaryFacet) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hPE : IsParetoEfficient φ U) (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (hne : U.Nonempty) (hconv : Convex ℝ U) (hc : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) :
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ EqOn V w (closure U) := by
  obtain ⟨w, hw⟩ := thm11ConstantConvex_final.{0} hI φ U f hφ hU hUb hPE hcomp hf hne hconv hc
  obtain ⟨V, hmem, hleast, _, _, heq⟩ :=
    least_supersolution_eqOn_of_dirichlet_convergence hI hφ hU hUb hPE hcomp hf hw
  exact ⟨V, w, hmem, hleast, hw.1, heq⟩

/-- On a nonempty convex domain with convex inverse square-root density, the
least finite-witness supersolution agrees with a Dirichlet solution on the
closure. This uses `LongestChainBoxInput`. -/
theorem least_supersolution_eqOn_inverse_root_convex
    (hI : LongestChainBoxInput) {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}
    (hφ : φ.HasBoundaryFacet) (hne : U.Nonempty) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hconv : Convex ℝ U) (hcomp : IsCompatible φ U)
    (hf : IsAdmissibleDensity U f) (hinv : ConvexOn ℝ U (fun x => (Real.sqrt (f x))⁻¹)) :
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ EqOn V w (closure U) := by
  obtain ⟨w, hw, _, hunique, hlimit⟩ :=
    thm11InverseRootConvex_final.{0} hI φ U f hφ hne hU hUb hconv hcomp hf hinv
  have hPE : IsParetoEfficient φ U := lemma41 thm21 φ U hU hUb hconv
  obtain ⟨V, hmem, hleast, _, _, heq⟩ :=
    least_supersolution_eqOn_of_dirichlet_convergence hI hφ hU hUb hPE hcomp hf
      ⟨hw, hunique, hlimit⟩
  exact ⟨V, w, hmem, hleast, hw, heq⟩

/-- Theorem B for globally positive continuous factors with surjective
coordinate primitives, from `LongestChainBoxInput`. -/
theorem thm11ProductDensity_final (hI : LongestChainBoxInput) : Thm11ProductDensityStmt.{u} :=
  thm11ProductDensity hI

/-- Theorem K: the printed Dirichlet conclusion holds for all admissible data
exactly when the norm has one opposite pair of facets. The proof uses
`LongestChainBoxInput`. -/
theorem thm11SharpnessK_final (hI : LongestChainBoxInput) : Thm11SharpnessKStmt.{u} :=
  thm11SharpnessK hI

end ParetoPeeling
