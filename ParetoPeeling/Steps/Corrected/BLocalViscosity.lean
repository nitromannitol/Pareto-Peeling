import ParetoPeeling.Steps.Corrected.BLocalMeasure

/-! # Local factors for Theorem B: viscosity transport at interior points

Only differentiability of the mass-coordinate map and its inverse at points of the open
coordinate box is used (the inverse is `C^1` at every interior point). -/

open Set MeasureTheory
open scoped InnerProductSpace

namespace ParetoPeeling

open Lemma23Counterexample (ellOne)

section
variable {α β : ℝ → ℝ} {a₁ a₂ b₁ b₂ s t : ℝ}

/-- The inverse of the mass-coordinate map is differentiable at the image of any point of the
open coordinate box. -/
theorem localMassCoordinates_symm_differentiableAt
    (hα : LocalFactor α a₁ a₂ s) (hβ : LocalFactor β b₁ b₂ t) {x : Plane}
    (hx0 : x 0 ∈ Ioo a₁ a₂) (hx1 : x 1 ∈ Ioo b₁ b₂) :
    DifferentiableAt ℝ (coordinateHomeomorph hα.homeo hβ.homeo).symm
      (coordinateHomeomorph hα.homeo hβ.homeo x) := by
  have h0 : hα.homeo.symm (hα.homeo (x 0)) ∈ Ioo a₁ a₂ := by
    rw [hα.homeo.symm_apply_apply]; exact hx0
  have h1 : hβ.homeo.symm (hβ.homeo (x 1)) ∈ Ioo b₁ b₂ := by
    rw [hβ.homeo.symm_apply_apply]; exact hx1
  have := coordinateMap_differentiableAt (x := coordinateHomeomorph hα.homeo hβ.homeo x)
    (A := hα.homeo.symm) (B := hβ.homeo.symm)
    (hα.hasDerivAt_homeo_symm h0).differentiableAt
    (hβ.hasDerivAt_homeo_symm h1).differentiableAt
  exact this

/-- The Hamiltonian of a test and its pullback through the inverse mass map are related by the
product density, at points of the open coordinate box. -/
theorem localMassCoordinates_test_hamiltonian
    (hα : LocalFactor α a₁ a₂ s) (hβ : LocalFactor β b₁ b₂ t)
    {ψ : Plane → ℝ} {x : Plane} (hx0 : x 0 ∈ Ioo a₁ a₂) (hx1 : x 1 ∈ Ioo b₁ b₂)
    (hψ : DifferentiableAt ℝ ψ x) :
    let T := coordinateHomeomorph hα.homeo hβ.homeo
    ellOne.effHamiltonian (gradient ψ x) = α (x 0) * β (x 1) *
      ellOne.effHamiltonian (gradient (ψ ∘ T.symm) (T x)) := by
  let T := coordinateHomeomorph hα.homeo hβ.homeo
  have hTinv : DifferentiableAt ℝ T.symm (T x) :=
    localMassCoordinates_symm_differentiableAt hα hβ hx0 hx1
  have hψ' : DifferentiableAt ℝ (ψ ∘ T.symm) (T x) := by
    apply DifferentiableAt.comp
    · simpa using hψ
    · exact hTinv
  have hαd := hα.hasDerivAt_homeo hx0
  have hβd := hβ.hasDerivAt_homeo hx1
  have h := ellOne_effHamiltonian_gradient_comp_coordinateMap
    (A := (hα.homeo : ℝ → ℝ)) (B := (hβ.homeo : ℝ → ℝ)) hαd.differentiableAt
    hβd.differentiableAt (by rw [hαd.deriv]; exact (hα.pos _ hx0).le)
    (by rw [hβd.deriv]; exact (hβ.pos _ hx1).le) (ψ := ψ ∘ T.symm) (x := x) hψ'
  rw [hαd.deriv, hβd.deriv] at h
  have heq : (fun y : Plane => (ψ ∘ T.symm)
      (pt (hα.homeo (y 0)) (hβ.homeo (y 1)))) = ψ := by
    funext y
    change ψ (T.symm (T y)) = ψ y
    rw [T.symm_apply_apply]
  rw [heq] at h
  exact h

/-- A constant-density viscosity solution pulls back to a product-density viscosity solution
under the local mass-coordinate homeomorphism, on any domain inside the coordinate box. -/
theorem localMassCoordinates_viscositySolution
    (hα : LocalFactor α a₁ a₂ s) (hβ : LocalFactor β b₁ b₂ t)
    (D : Set Plane) (c : ℝ) (w : Plane → ℝ)
    (hbox : ∀ x ∈ (coordinateHomeomorph hα.homeo hβ.homeo) ⁻¹' D,
      x 0 ∈ Ioo a₁ a₂ ∧ x 1 ∈ Ioo b₁ b₂)
    (hw : IsViscositySolution ellOne.effHamiltonian (fun _ => c) D w) (hD : IsOpen D) :
    let T := coordinateHomeomorph hα.homeo hβ.homeo
    IsViscositySolution ellOne.effHamiltonian
      (fun x => c * α (x 0) * β (x 1)) (T ⁻¹' D) (w ∘ T) := by
  let T := coordinateHomeomorph hα.homeo hβ.homeo
  have hcont : ContinuousOn (w ∘ T) (T ⁻¹' D) :=
    hw.1.comp T.continuous.continuousOn (fun _ hx => hx)
  refine ⟨hcont, ⟨hcont.upperSemicontinuousOn, ?_⟩,
    ⟨hcont.lowerSemicontinuousOn, ?_⟩⟩
  all_goals
    intro x hx ψ hψ ht
    obtain ⟨hx0, hx1⟩ := hbox x hx
    have hd : DifferentiableAt ℝ ψ x := hψ.differentiableAt
    have hd' : DifferentiableAt ℝ (ψ ∘ T.symm) (T x) := by
      apply DifferentiableAt.comp
      · simpa using hd
      · exact localMassCoordinates_symm_differentiableAt hα hβ hx0 hx1
    have hh := localMassCoordinates_test_hamiltonian hα hβ hx0 hx1 hd
    have hprod : 0 ≤ α (x 0) * β (x 1) := mul_nonneg (hα.pos _ hx0).le (hβ.pos _ hx1).le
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

end

end ParetoPeeling
