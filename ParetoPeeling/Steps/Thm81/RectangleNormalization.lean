import ParetoPeeling.Steps.Thm81.HomogeneousMapping

/-! Normalizing orthant rectangles by positive diagonal maps. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Coordinatewise division by nonzero side lengths. -/
noncomputable def rectangleNormalize {d : ℕ} (q : Fin d → ℝ) (hq : ∀ j, q j ≠ 0) :
    Space d ≃ₗ[ℝ] Space d where
  toFun x := WithLp.toLp 2 (fun j => x j / q j)
  invFun x := WithLp.toLp 2 (fun j => x j * q j)
  left_inv x := by
    apply PiLp.ext
    intro j
    change x j / q j * q j = x j
    exact div_mul_cancel₀ _ (hq j)
  right_inv x := by
    apply PiLp.ext
    intro j
    change x j * q j / q j = x j
    exact mul_div_cancel_right₀ _ (hq j)
  map_add' x y := by
    apply PiLp.ext
    intro j
    change (x j + y j) / q j = x j / q j + y j / q j
    exact add_div _ _ _
  map_smul' c x := by
    apply PiLp.ext
    intro j
    change c * x j / q j = c * (x j / q j)
    ring

/-- The determinant of the normalizing map is the product of reciprocal
side lengths. -/
theorem rectangleNormalize_det {d : ℕ} (q : Fin d → ℝ) (hq : ∀ j, q j ≠ 0) :
    LinearMap.det (rectangleNormalize q hq : Space d →ₗ[ℝ] Space d) = ∏ j, (q j)⁻¹ := by
  classical
  let b := PiLp.basisFun 2 ℝ (Fin d)
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b (rectangleNormalize q hq : Space d →ₗ[ℝ] Space d) =
      Matrix.diagonal (fun j => (q j)⁻¹) := by
    ext i j
    rw [LinearMap.toMatrix_apply, PiLp.basisFun_repr]
    change (b j) i / q i = _
    by_cases hij : i = j <;> simp [b, PiLp.basisFun_apply, hij, one_div]
  rw [hm, Matrix.det_diagonal]

/-- The half-open rectangle with lower corner zero and given upper corner. -/
def orthantRectangle {d : ℕ} (q : Fin d → ℝ) : Set (Space d) :=
  {x | ∀ j, x j ∈ Ico (0 : ℝ) (q j)}

/-- A positive rectangle has the same factorial tail bound as the unit cube,
with intensity multiplied by the product of its side lengths. -/
theorem poisson_homogeneous_rectangle_chain_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X (ENNReal.ofReal ρ • volume))
    (q : Fin d → ℝ) (hq : ∀ j, 0 < q j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ orthantRectangle q) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      (ρ * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d := by
  let A := rectangleNormalize q (fun j => ne_of_gt (hq j))
  have hmap : ∀ x ∈ orthantRectangle q, A x ∈ unitGridCube d := by
    intro x hx j
    change 0 ≤ x j / q j ∧ x j / q j < 1
    exact ⟨div_nonneg (hx j).1 (hq j).le, (div_lt_one (hq j)).2 (hx j).2⟩
  have hmono : ∀ x ∈ orthantRectangle q, ∀ y ∈ orthantRectangle q,
      (∀ j, x j ≤ y j) → ∀ j, A x j ≤ A y j := by
    intro x _ y _ hxy j
    change x j / q j ≤ y j / q j
    exact div_le_div_of_nonneg_right (hxy j) (hq j).le
  have hdet : |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹| = ∏ j, q j := by
    rw [show A = rectangleNormalize q (fun j => ne_of_gt (hq j)) from rfl,
      rectangleNormalize_det, Finset.prod_inv_distrib]
    simp only [inv_inv]
    exact abs_of_nonneg (Finset.prod_nonneg fun j _ => (hq j).le)
  simpa only [hdet] using
    poisson_homogeneous_chain_linear_normalization_le hd ρ hρ hX A (orthantRectangle q) hmap hmono

end ParetoPeeling.HigherDim
