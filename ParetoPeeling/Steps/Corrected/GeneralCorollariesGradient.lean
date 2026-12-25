import ParetoPeeling.Steps.Corrected.GeneralCorollariesHamiltonian

/-! # Gradients under mass-coordinate changes -/
open MeasureTheory
open scoped InnerProductSpace
namespace ParetoPeeling

/-- The derivative of a coordinatewise map acts diagonally. -/
theorem coordinateMap_fderiv_apply {A B : ℝ → ℝ} {x d : Plane}
    (hA : DifferentiableAt ℝ A (x 0)) (hB : DifferentiableAt ℝ B (x 1)) :
    fderiv ℝ (fun y : Plane => pt (A (y 0)) (B (y 1))) x d =
      pt (deriv A (x 0) * d 0) (deriv B (x 1) * d 1) := by
  let T : Plane → Plane := fun y => pt (A (y 0)) (B (y 1))
  have hT : DifferentiableAt ℝ T x := by
    apply (differentiableAt_piLp 2).2
    intro i
    fin_cases i
    · exact hA.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt
    · exact hB.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1).differentiableAt
  apply plane_ext_iff.mpr
  constructor
  · have h1 := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (T x) 0).comp x hT.hasFDerivAt).fderiv
    have h2 := (hA.hasDerivAt.hasFDerivAt.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0)).fderiv
    have he : (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).comp (fderiv ℝ T x) =
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv A (x 0))).comp
          (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0) := by
      rw [← h1, ← h2]
      rfl
    have hd := congrArg (fun L : Plane →L[ℝ] ℝ => L d) he
    simpa [T, mul_comm] using hd
  · have h1 := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (T x) 1).comp x hT.hasFDerivAt).fderiv
    have h2 := (hB.hasDerivAt.hasFDerivAt.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1)).fderiv
    have he : (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).comp (fderiv ℝ T x) =
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv B (x 1))).comp
          (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1) := by
      rw [← h1, ← h2]
      rfl
    have hd := congrArg (fun L : Plane →L[ℝ] ℝ => L d) he
    simpa [T, mul_comm] using hd

/-- The gradient of a test function composed with a coordinatewise map. -/
theorem gradient_comp_coordinateMap {A B : ℝ → ℝ} {ψ : Plane → ℝ} {x : Plane}
    (hA : DifferentiableAt ℝ A (x 0)) (hB : DifferentiableAt ℝ B (x 1))
    (hψ : DifferentiableAt ℝ ψ (pt (A (x 0)) (B (x 1)))) :
    gradient (fun y : Plane => ψ (pt (A (y 0)) (B (y 1)))) x =
      pt (deriv A (x 0) * gradient ψ (pt (A (x 0)) (B (x 1))) 0)
        (deriv B (x 1) * gradient ψ (pt (A (x 0)) (B (x 1))) 1) := by
  let T : Plane → Plane := fun y => pt (A (y 0)) (B (y 1))
  have hT : DifferentiableAt ℝ T x := by
    apply (differentiableAt_piLp 2).2
    intro i
    fin_cases i
    · exact hA.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).differentiableAt
    · exact hB.comp x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1).differentiableAt
  have hgrad (d : Plane) :
      ⟪gradient (ψ ∘ T) x, d⟫_ℝ = ⟪gradient ψ (T x), fderiv ℝ T x d⟫_ℝ := by
    rw [inner_gradient_left, fderiv_comp x hψ hT]
    simp only [ContinuousLinearMap.comp_apply, inner_gradient_left]
  apply plane_ext_iff.mpr
  constructor
  · have h := hgrad (pt 1 0)
    rw [coordinateMap_fderiv_apply hA hB] at h
    rw [inner_eq_coord, inner_eq_coord] at h
    simp only [pt_zero, pt_one, mul_zero, mul_one, add_zero] at h
    simpa [T, Function.comp_def, mul_comm] using h
  · have h := hgrad (pt 0 1)
    rw [coordinateMap_fderiv_apply hA hB] at h
    rw [inner_eq_coord, inner_eq_coord] at h
    simp only [pt_zero, pt_one, mul_zero, mul_one, zero_add] at h
    simpa [T, Function.comp_def, mul_comm] using h

/-- The ℓ¹ Hamiltonian of a composed test scales by the Jacobian of an
increasing coordinate map. -/
theorem ellOne_effHamiltonian_gradient_comp_coordinateMap {A B : ℝ → ℝ}
    {ψ : Plane → ℝ} {x : Plane}
    (hA : DifferentiableAt ℝ A (x 0)) (hB : DifferentiableAt ℝ B (x 1))
    (ha : 0 ≤ deriv A (x 0)) (hb : 0 ≤ deriv B (x 1))
    (hψ : DifferentiableAt ℝ ψ (pt (A (x 0)) (B (x 1)))) :
    Lemma23Counterexample.ellOne.effHamiltonian
      (gradient (fun y : Plane => ψ (pt (A (y 0)) (B (y 1)))) x) =
    deriv A (x 0) * deriv B (x 1) *
      Lemma23Counterexample.ellOne.effHamiltonian (gradient ψ (pt (A (x 0)) (B (x 1)))) := by
  rw [gradient_comp_coordinateMap hA hB hψ, ellOne_effHamiltonian_diagonal _ ha hb]

end ParetoPeeling
