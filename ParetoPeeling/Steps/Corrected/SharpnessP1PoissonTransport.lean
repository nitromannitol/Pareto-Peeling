import ParetoPeeling.Steps.Corrected.SharpnessAffine

/-! # Coordinate transport of inhomogeneous Poisson clouds -/

open Set MeasureTheory ProbabilityTheory

namespace ParetoPeeling

/-- The inverse determinant-one frame transports a cloud with transported
density to the cloud with its original density. -/
theorem sharpnessP1_poisson_inverse_density (M : Plane ≃ₗ[ℝ] Plane)
    (hdet : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1)
    {U : Set Plane} (hU : IsOpen U) (f : Plane → ℝ) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Set Plane)
    (hX : IsPoissonPointProcess P X
      (poissonIntensity (M '' U) fun x => (n : ℝ) * f (M.symm x))) :
    IsPoissonPointProcess P (fun ω => M.symm '' X ω)
      (poissonIntensity U fun x => (n : ℝ) * f x) := by
  have hdet' : LinearMap.det (M.symm : Plane →ₗ[ℝ] Plane) = 1 := by
    rw [LinearEquiv.det_coe_symm, hdet, inv_one]
  have ho : IsOpen (M '' U) := M.toContinuousLinearEquiv.isOpenMap _ hU
  have h := sharpness_poisson_image M.symm hdet' ho (fun x => f (M.symm x)) n P X hX
  have heq : M.symm '' (M '' U) = U := by
    rw [Set.image_image]
    simp only [LinearEquiv.symm_apply_apply, Set.image_id']
  simpa only [heq, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply] using h

end ParetoPeeling
