import ParetoPeeling.Steps.Thm81.PrismLinear

/-! Dependence of prism volume on its transverse scale. -/

open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The determinant of a prism map scales linearly in the thin direction. -/
theorem prismLinear_det_scale {d : ℕ} (i j : Fin d) (hji : j ≠ i) (δ : ℝ) :
    LinearMap.det (prismLinear i j δ) = δ * LinearMap.det (prismLinear i j 1) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M := LinearMap.toMatrix b b (prismLinear i j (1 : ℝ))
  let v : Fin d → ℝ := fun k => if k = i then δ else 1
  have hmat : LinearMap.toMatrix b b (prismLinear i j δ) =
      Matrix.of (fun k l => v l * M k l) := by
    ext k l
    dsimp only [M, v, b, Matrix.of_apply]
    simp [LinearMap.toMatrix_apply, prismLinear, prismCoords, PiLp.single_apply]
    split_ifs <;> try ring <;> exfalso <;> grind
  rw [← LinearMap.det_toMatrix b (prismLinear i j δ), hmat, Matrix.det_mul_row,
    LinearMap.det_toMatrix]
  have hp : ∏ k : Fin d, v k = δ := by
    simp [v, Finset.prod_ite_eq']
  rw [hp]

end ParetoPeeling.HigherDim
