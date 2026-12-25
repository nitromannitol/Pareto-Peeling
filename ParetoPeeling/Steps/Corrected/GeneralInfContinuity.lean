import ParetoPeeling.Steps.Corrected.GeneralInfConvolution

/-! # Continuity of quadratic inf-convolution -/

open Set Filter
open scoped Topology

namespace ParetoPeeling

/-- A uniform bound on the original function bounds every minimizing
displacement uniformly. -/
theorem generalInfConvolution_minimizer_norm_le {b : Plane → ℝ} (hb : ∀ x, 0 ≤ b x)
    {B ε : ℝ} (hB : ∀ x, b x ≤ B) (hε : 0 < ε) {x q : Plane}
    (hq : generalInfConvolution b ε x = b (x - q) + ‖q‖ ^ 2 / (2 * ε)) :
    ‖q‖ ≤ 2 * ε * B + 1 := by
  have hsq := generalInfConvolution_minimizer_sq_le hb hε hq
  have hB0 : 0 ≤ B := (hb x).trans (hB x)
  have hsq' : ‖q‖ ^ 2 ≤ 2 * ε * B := hsq.trans (by nlinarith [hB x])
  have hn := norm_nonneg q
  have hp : 0 ≤ 2 * ε * B := by positivity
  nlinarith [sq_nonneg (‖q‖ - 1)]

/-- A minimizing displacement provides a uniform quadratic modulus of
continuity, in either direction. -/
theorem generalInfConvolution_sub_le {b : Plane → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hlsc : LowerSemicontinuous b)
    {B ε : ℝ} (hB : ∀ x, b x ≤ B) (hε : 0 < ε) (x y : Plane) :
    generalInfConvolution b ε y - generalInfConvolution b ε x ≤
      (2 * (2 * ε * B + 1) * ‖y - x‖ + ‖y - x‖ ^ 2) / (2 * ε) := by
  obtain ⟨q, hq⟩ := generalInfConvolution_exists_minimizer hb hlsc hε x
  have hqn := generalInfConvolution_minimizer_norm_le hb hB hε hq
  let d := y - x
  have hcomp := generalInfConvolution_le_competitor hb hε y (d + q)
  have he : y - (d + q) = x - q := by dsimp [d]; abel
  rw [he] at hcomp
  have htri : ‖d + q‖ ≤ ‖d‖ + ‖q‖ := norm_add_le _ _
  have hdn : 0 ≤ ‖d‖ := norm_nonneg _
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg _
  have hR : 0 ≤ 2 * ε * B + 1 := by
    have hB0 : 0 ≤ B := (hb x).trans (hB x)
    positivity
  have hsq : ‖d + q‖ ^ 2 ≤ (‖d‖ + ‖q‖) ^ 2 := by nlinarith [norm_nonneg (d + q)]
  have hnum : ‖d + q‖ ^ 2 - ‖q‖ ^ 2 ≤
      2 * (2 * ε * B + 1) * ‖d‖ + ‖d‖ ^ 2 := by nlinarith
  have hden : 0 < 2 * ε := by positivity
  apply (le_div_iff₀ hden).2
  have hcomp' : (generalInfConvolution b ε y - generalInfConvolution b ε x) * (2 * ε) ≤
      ‖d + q‖ ^ 2 - ‖q‖ ^ 2 := by
    apply (le_div_iff₀ hden).1
    rw [hq, sub_div]
    linarith
  exact hcomp'.trans (by simpa [d] using hnum)

/-- The quadratic inf-convolution of a bounded nonnegative lower
semicontinuous function is continuous. -/
theorem generalInfConvolution_continuous {b : Plane → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hlsc : LowerSemicontinuous b)
    {B ε : ℝ} (hB : ∀ x, b x ≤ B) (hε : 0 < ε) :
    Continuous (generalInfConvolution b ε) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro η hη
  let R := 2 * ε * B + 1
  let K := (2 * R + 1) / (2 * ε)
  have hB0 : 0 ≤ B := (hb x).trans (hB x)
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ := min 1 (η / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη (by linarith))
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hd : ‖y - x‖ < δ := by simpa [dist_eq_norm] using hy
  have hd0 : 0 ≤ ‖y - x‖ := norm_nonneg _
  have hd1 : ‖y - x‖ ≤ 1 := le_trans hd.le (min_le_left _ _)
  have hsq : ‖y - x‖ ^ 2 ≤ ‖y - x‖ := by nlinarith
  have hbound : (2 * R * ‖y - x‖ + ‖y - x‖ ^ 2) / (2 * ε) ≤ K * ‖y - x‖ := by
    dsimp [K]
    apply (div_le_iff₀ (by positivity : 0 < 2 * ε)).2
    field_simp
    nlinarith
  have hu := (generalInfConvolution_sub_le hb hlsc hB hε x y).trans (by simpa [R] using hbound)
  have hl := (generalInfConvolution_sub_le hb hlsc hB hε y x).trans (by simpa [R, norm_sub_rev] using hbound)
  rw [norm_sub_rev x y] at hl
  have hsmall : K * ‖y - x‖ < η := by
    have hden : 0 < K + 1 := by linarith
    have hh : ‖y - x‖ < η / (K + 1) := lt_of_lt_of_le hd (min_le_right _ _)
    have hh' := (lt_div_iff₀ hden).mp hh
    nlinarith
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

end ParetoPeeling
