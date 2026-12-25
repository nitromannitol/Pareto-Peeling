import ParetoPeeling.Proofs.Sec8.Thm81Cells
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Change of variables for the physical prism cells. -/

open MeasureTheory Set
open scoped ENNReal

namespace ParetoPeeling.Thm81

/-- Matrix of the scaled thin-domain coordinates. -/
noncomputable def prismCoordinateMatrix (δ h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(δ * h)⁻¹, -(δ * h)⁻¹, 0; h⁻¹, h⁻¹, 0; 0, 0, h⁻¹]

/-- Its determinant in factored form. -/
theorem det_prismCoordinateMatrix (δ h : ℝ) :
    (prismCoordinateMatrix δ h).det = 2 * (δ * h)⁻¹ * h⁻¹ * h⁻¹ := by
  simp [prismCoordinateMatrix, Matrix.det_fin_three, Matrix.cons_val_two]
  ring

/-- The coordinate map is the matrix map composed with the volume-preserving
    equivalence from Euclidean space to coordinate functions. -/
theorem prismCoordinates_eq_matrix (δ h : ℝ) :
    prismCoordinates δ h = Matrix.toLin' (prismCoordinateMatrix δ h) ∘ WithLp.ofLp := by
  funext x i
  fin_cases i <;>
    simp [prismCoordinates, prismCoordinateMatrix, Matrix.toLin'_apply, Matrix.mulVec,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, div_eq_mul_inv] <;> ring

/-- The Poisson coordinate map sends Euclidean volume to a constant multiple
    of coordinate-space volume. -/
theorem map_prismCoordinates_volume {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) :
    Measure.map (prismCoordinates δ h) (volume : Measure Space3) =
      ENNReal.ofReal (δ * h ^ 3 / 2) • (volume : Measure (Fin 3 → ℝ)) := by
  have hdetpos : 0 < (prismCoordinateMatrix δ h).det := by
    rw [det_prismCoordinateMatrix]
    positivity
  have hdet : (prismCoordinateMatrix δ h).det ≠ 0 := ne_of_gt hdetpos
  have hval : |(prismCoordinateMatrix δ h).det|⁻¹ = δ * h ^ 3 / 2 := by
    rw [abs_of_pos hdetpos, det_prismCoordinateMatrix]
    field_simp
  rw [prismCoordinates_eq_matrix, ← Measure.map_map]
  · rw [(PiLp.volume_preserving_ofLp (Fin 3)).map_eq,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, abs_inv, hval]
  · exact (LinearMap.continuous_on_pi _).measurable
  · exact (PiLp.volume_preserving_ofLp (Fin 3)).measurable

/-- The volume of a physical shell cell. -/
theorem volume_prismCell {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (ε : ℝ) (ℓ : ℕ) (c : Fin 8) :
    volume (prismCell δ h ε ℓ c) =
      ENNReal.ofReal (δ * h ^ 3 / 2) * ENNReal.ofReal (2 * ε) ^ 3 := by
  rw [prismCell, ← Measure.map_apply (measurable_prismCoordinates δ h)
    (isOpen_normalizedPrismCell ε ((ℓ : ℝ) + 1) c).measurableSet,
    map_prismCoordinates_volume hδ hh, Measure.smul_apply, smul_eq_mul,
    volume_normalizedPrismCell]

end ParetoPeeling.Thm81
