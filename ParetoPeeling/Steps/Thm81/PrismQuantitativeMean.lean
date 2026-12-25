import ParetoPeeling.Steps.Thm81.PrismDeterminantScale
import ParetoPeeling.Steps.Thm81.PhysicalPrismAllIndices

/-! Scale-independent occupation intensity in thin prisms. -/

namespace ParetoPeeling.HigherDim

/-- Increasing normalized cell radius by the reciprocal root of the thin
scale keeps the physical Poisson mean unchanged. -/
theorem prism_scaled_cell_mean {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {δ : ℝ} (hδ : 0 < δ) (E : ℝ) :
    |LinearMap.det (prismLinear i j δ)| *
        (2 * (E / δ ^ (1 / (d : ℝ)))) ^ d =
      |LinearMap.det (prismLinear i j 1)| * (2 * E) ^ d := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have ht : ((δ ^ (1 / (d : ℝ))) ^ d) = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    simp [hd]
  have ht0 : δ ^ (1 / (d : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hδ _)
  rw [prismLinear_det_scale i j hji δ, abs_mul, abs_of_pos hδ]
  rw [show 2 * (E / δ ^ (1 / (d : ℝ))) = (2 * E) / δ ^ (1 / (d : ℝ)) by ring,
    div_pow, ht]
  field_simp

end ParetoPeeling.HigherDim
