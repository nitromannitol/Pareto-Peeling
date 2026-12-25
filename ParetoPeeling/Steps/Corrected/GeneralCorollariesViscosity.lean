import ParetoPeeling.Steps.Corrected.GeneralViscosityDifferentiable
import ParetoPeeling.Steps.Corrected.GeneralCorollariesBoundary

/-! # Viscosity test transport in mass coordinates -/
open MeasureTheory
open scoped InnerProductSpace
namespace ParetoPeeling
open Lemma23Counterexample (ellOne)

/-- The Hamiltonian of a test and its pullback through the inverse mass map
are related by the product density. -/
theorem massCoordinates_test_hamiltonian (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume))
    {ψ : Plane → ℝ} {x : Plane} (hψ : DifferentiableAt ℝ ψ x) :
    let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
      (massPrimitiveHomeomorph β hβ hβpos hβsurj)
    ellOne.effHamiltonian (gradient ψ x) = α (x 0) * β (x 1) *
      ellOne.effHamiltonian (gradient (ψ ∘ T.symm) (T x)) := by
  let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj)
  have hTinv : DifferentiableAt ℝ T.symm (T x) :=
    ((massCoordinates_contDiff α β hα hβ hαpos hβpos hαsurj hβsurj).2.differentiable
      (by norm_num)) (T x)
  have hψ' : DifferentiableAt ℝ (ψ ∘ T.symm) (T x) := by
    apply DifferentiableAt.comp
    · simpa using hψ
    · exact hTinv
  have hαd := massPrimitive_hasDerivAt hα (x 0)
  have hβd := massPrimitive_hasDerivAt hβ (x 1)
  have h := ellOne_effHamiltonian_gradient_comp_coordinateMap hαd.differentiableAt
    hβd.differentiableAt (by rw [hαd.deriv]; exact (hαpos _).le)
    (by rw [hβd.deriv]; exact (hβpos _).le) hψ'
  rw [hαd.deriv, hβd.deriv] at h
  have heq : (fun y : Plane => (ψ ∘ T.symm)
      (pt (intervalIntegral α 0 (y 0) volume) (intervalIntegral β 0 (y 1) volume))) = ψ := by
    funext y
    change ψ (T.symm (T y)) = ψ y
    rw [T.symm_apply_apply]
  rw [heq] at h
  exact h

/-- A constant-density viscosity solution pulls back to a product-density
viscosity solution under the mass-coordinate homeomorphism. -/
theorem massCoordinates_viscositySolution (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume))
    (D : Set Plane) (hD : IsOpen D) (c : ℝ) (w : Plane → ℝ)
    (hw : IsViscositySolution ellOne.effHamiltonian (fun _ => c) D w) :
    let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
      (massPrimitiveHomeomorph β hβ hβpos hβsurj)
    IsViscositySolution ellOne.effHamiltonian (fun x => c * α (x 0) * β (x 1))
      (T ⁻¹' D) (w ∘ T) := by
  let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj)
  have hcont : ContinuousOn (w ∘ T) (T ⁻¹' D) :=
    hw.1.comp T.continuous.continuousOn (fun _ hx => hx)
  refine ⟨hcont, ⟨hcont.upperSemicontinuousOn, ?_⟩,
    ⟨hcont.lowerSemicontinuousOn, ?_⟩⟩
  all_goals
    intro x hx ψ hψ ht
    have hd : DifferentiableAt ℝ ψ x := hψ.differentiableAt
    have hd' : DifferentiableAt ℝ (ψ ∘ T.symm) (T x) := by
      apply DifferentiableAt.comp
      · simpa using hd
      · exact ((massCoordinates_contDiff α β hα hβ hαpos hβpos hαsurj hβsurj).2.differentiable
          (by norm_num)) (T x)
    have hh := massCoordinates_test_hamiltonian α β hα hβ hαpos hβpos hαsurj hβsurj hd
    have hprod : 0 ≤ α (x 0) * β (x 1) := mul_nonneg (hαpos _).le (hβpos _).le
  · have ht' := ht.comp_homeomorph_symm T
    have hi := hw.2.1.le_of_differentiable_test hD (prop26 ellOne).2 continuousAt_const
      hx hd' ht'
    rw [hh]
    nlinarith [mul_le_mul_of_nonneg_left hi hprod]
  · have ht' := ht.comp_homeomorph_symm T
    have hi := hw.2.2.le_of_differentiable_test hD (prop26 ellOne).2 continuousAt_const
      hx hd' ht'
    rw [hh]
    nlinarith [mul_le_mul_of_nonneg_left hi hprod]

universe u

/-- The product-density theorem follows from the mass-coordinate viscosity
transport and the constant-density convex-envelope solution. -/
theorem thm11ProductDensity (hI : LongestChainBoxInput) : Thm11ProductDensityStmt.{u} := by
  apply thm11ProductDensity_of_viscosity hI
  intro α β hα hβ hαpos hβpos hαsurj hβsurj D hne hD hb hconv c hc
  have hfacet : ellOne.HasBoundaryFacet :=
    PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty.2
      ⟨Prop43Refutation.cornerUR, Prop43Refutation.cornerUR_mem⟩
  have hpe : IsParetoEfficient ellOne D := lemma41 thm21 ellOne D hD hb hconv
  have hcomp : IsCompatible ellOne D :=
    prop45 thm21 ellOne D Lemma43Printed.isPolyhedral_ellOne hb hD hpe
  have hw := constantConvexEnvelope_dirichlet ellOne hfacet hD hb hne hconv hcomp hc
    (f := fun _ => c) (by simp)
  exact massCoordinates_viscositySolution α β hα hβ hαpos hβpos hαsurj hβsurj D hD c _ hw.2.1

end ParetoPeeling
