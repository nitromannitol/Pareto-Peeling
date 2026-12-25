import ParetoPeeling.Steps.Corrected.ConstantConvexSubsolution
import ParetoPeeling.Steps.Corrected.ConstantConvexBoundaryZero
import ParetoPeeling.Proofs.Sec4.Comparison

/-! # The support envelope as a Dirichlet solution -/

open Set

namespace ParetoPeeling

/-- The support envelope solves the constant-density Dirichlet problem. -/
theorem constantConvexEnvelope_dirichlet (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet)
    {U : Set Plane} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hUconv : Convex ℝ U) (hcomp : IsCompatible φ U)
    {f : Plane → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ x ∈ U, f x = c) :
    IsViscositySolutionDirichlet φ.effHamiltonian f U (constantConvexEnvelope φ U c) := by
  have hcont := constantConvexEnvelope_continuousOn_closure φ hφ hUo hUconv hUne hUb hcomp hc
  have hsub := constantConvexEnvelope_subsolution φ hφ hUo hUb hUconv hc
  have hsuper := constantConvexEnvelope_supersolution φ hφ hUo hUb hUconv hc
  refine ⟨hcont, ⟨hcont.mono subset_closure, ⟨hsub.1, ?_⟩, ⟨hsuper.1, ?_⟩⟩, ?_⟩
  · intro x hx ψ hψ ht
    rw [hf x hx]
    exact hsub.2 x hx ψ hψ ht
  · intro x hx ψ hψ ht
    rw [hf x hx]
    exact hsuper.2 x hx ψ hψ ht
  · intro x hx
    exact constantConvexEnvelope_eq_zero_on_frontier φ hUo hUconv hUne hUb hcomp c hx

/-- Every Dirichlet solution agrees with the support envelope on the closure. -/
theorem constantConvexEnvelope_unique (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet)
    {U : Set Plane} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUne : U.Nonempty) (hUconv : Convex ℝ U) (hcomp : IsCompatible φ U)
    {f : Plane → ℝ} (hf : IsAdmissibleDensity U f) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ x ∈ U, f x = c) {v : Plane → ℝ}
    (hv : IsViscositySolutionDirichlet φ.effHamiltonian f U v) :
    EqOn v (constantConvexEnvelope φ U c) (closure U) := by
  have hV := constantConvexEnvelope_dirichlet φ hφ hUo hUb hUne hUconv hcomp hc hfc
  have key : ∀ {a b : Plane → ℝ}, IsViscositySolutionDirichlet φ.effHamiltonian f U a →
      IsViscositySolutionDirichlet φ.effHamiltonian f U b → ∀ x ∈ U, a x ≤ b x := fun ha hb =>
    lemma44_comparison φ U f hUo hUb hf.2.1 hf.2.2 _ _ ha.1.upperSemicontinuousOn
      hb.1.lowerSemicontinuousOn ha.2.1.2.1 hb.2.1.2.2
      (fun x hx => ((ha.2.2 x hx).trans (hb.2.2 x hx).symm).le)
  intro x hx
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · exact le_antisymm (key hv hV x hx) (key hV hv x hx)
  · exact (hv.2.2 x hx).trans (hV.2.2 x hx).symm

/-- Formula for the unique Dirichlet solution in the constant-convex theorem. -/
theorem thm11ConstantConvexFormula : Thm11ConstantConvexFormulaStmt := by
  intro φ U f c hφ hUo hUb _ hcomp hf hUne hUconv hc hfc v hv
  exact constantConvexEnvelope_unique φ hφ hUo hUb hUne hUconv hcomp hf hc hfc hv

end ParetoPeeling
