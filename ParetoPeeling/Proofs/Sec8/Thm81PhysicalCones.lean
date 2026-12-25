import ParetoPeeling.Proofs.Sec8.Thm81CellCones

/-! Transfer of normalized prism cones to physical coordinate cones. -/

namespace ParetoPeeling.Thm81

/-- Prism coordinates preserve subtraction. -/
theorem prismCoordinates_sub (δ h : ℝ) (x y : Space3) :
    prismCoordinates δ h (y - x) = prismCoordinates δ h y - prismCoordinates δ h x := by
  funext i
  fin_cases i <;> simp [prismCoordinates, Matrix.cons_val_two, PiLp.sub_apply, div_sub_div_same] <;> ring

/-- Rescaling prism coordinates recovers the physical coordinate combinations. -/
theorem prismCoordinates_rescale {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (z : Space3) :
    h * prismCoordinates δ h z 0 = (z 0 - z 1) / δ ∧
    h * prismCoordinates δ h z 1 = z 0 + z 1 ∧
    h * prismCoordinates δ h z 2 = z 2 := by
  change h * ((z 0 - z 1) / (δ * h)) = (z 0 - z 1) / δ ∧
    h * ((z 0 + z 1) / h) = z 0 + z 1 ∧ h * (z 2 / h) = z 2
  constructor
  · field_simp
  constructor <;> field_simp

/-- The first positive normalized cone maps to the first physical strict cone. -/
theorem prismCoordinates_first_cone {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (z : Space3)
    (hs : 0 < prismCoordinates δ h z 0)
    (hv : 2 * |prismCoordinates δ h z 2| < prismCoordinates δ h z 1) :
    0 < z 0 ∧ ∀ j : Fin 3, j ≠ 0 → |z j| < z 0 := by
  obtain ⟨hs', hv', hw'⟩ := prismCoordinates_rescale hδ hh z
  have hs0 : 0 < (z 0 - z 1) / δ := by rw [← hs']; exact mul_pos hh hs
  have hv0 : 2 * |z 2| < z 0 + z 1 := by
    have h' := mul_lt_mul_of_pos_left hv hh
    have ha : h * |prismCoordinates δ h z 2| = |z 2| := by
      calc h * |prismCoordinates δ h z 2| = |h * prismCoordinates δ h z 2| := by
            rw [abs_mul, abs_of_pos hh]
        _ = _ := congrArg abs hw'
    nlinarith [hv']
  apply first_strictCoordinateCone hδ hs0 hv0
  · field_simp
  · rfl

/-- The second positive normalized cone maps to the second physical strict cone. -/
theorem prismCoordinates_second_cone {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (z : Space3)
    (hs : prismCoordinates δ h z 0 < 0)
    (hv : 2 * |prismCoordinates δ h z 2| < prismCoordinates δ h z 1) :
    0 < z 1 ∧ ∀ j : Fin 3, j ≠ 1 → |z j| < z 1 := by
  obtain ⟨hs', hv', hw'⟩ := prismCoordinates_rescale hδ hh z
  have hs0 : (z 0 - z 1) / δ < 0 := by rw [← hs']; exact mul_neg_of_pos_of_neg hh hs
  have hv0 : 2 * |z 2| < z 0 + z 1 := by
    have h' := mul_lt_mul_of_pos_left hv hh
    have ha : h * |prismCoordinates δ h z 2| = |z 2| := by
      calc h * |prismCoordinates δ h z 2| = |h * prismCoordinates δ h z 2| := by
            rw [abs_mul, abs_of_pos hh]
        _ = _ := congrArg abs hw'
    nlinarith [hv']
  apply second_strictCoordinateCone hδ hs0 hv0
  · field_simp
  · rfl

/-- The third positive normalized cone maps to the third physical strict cone. -/
theorem prismCoordinates_third_cone {δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 0 < h) (z : Space3)
    (hw : |prismCoordinates δ h z 0| + |prismCoordinates δ h z 1| <
      2 * prismCoordinates δ h z 2) :
    0 < z 2 ∧ ∀ j : Fin 3, j ≠ 2 → |z j| < z 2 := by
  obtain ⟨hs', hv', hw'⟩ := prismCoordinates_rescale hδ hh z
  have hw0 : |(z 0 - z 1) / δ| + |z 0 + z 1| < 2 * z 2 := by
    have h' := mul_lt_mul_of_pos_left hw hh
    have ha : h * |prismCoordinates δ h z 0| = |(z 0 - z 1) / δ| := by
      calc h * |prismCoordinates δ h z 0| = |h * prismCoordinates δ h z 0| := by
            rw [abs_mul, abs_of_pos hh]
        _ = _ := congrArg abs hs'
    have hb : h * |prismCoordinates δ h z 1| = |z 0 + z 1| := by
      calc h * |prismCoordinates δ h z 1| = |h * prismCoordinates δ h z 1| := by
            rw [abs_mul, abs_of_pos hh]
        _ = _ := congrArg abs hv'
    nlinarith [hw']
  apply third_strictCoordinateCone hδ.le hδ1 hw0
  · field_simp
  · rfl

end ParetoPeeling.Thm81
