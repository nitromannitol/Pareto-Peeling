import ParetoPeeling.Defs.HigherDim

/-! # Quadratic inf-convolution in dimension d

Ported from the planar general files `Steps/Corrected/GeneralInfConvolution` and
`GeneralInfContinuity`: displacement form `b_ε(x) = sInf {b (x - q) + ‖q‖^2 / (2 ε) | q}`.
The planar finite-witness and viscosity lemmas are not ported; they are restated for `HigherDim`
where needed (the comparison with every efficient-level supersolution). -/


/-! # Quadratic inf-convolution of a lower semicontinuous function -/

open Set

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- Quadratic inf-convolution in displacement coordinates. -/
noncomputable def generalInfConvolution (b : Space d → ℝ) (ε : ℝ) (x : Space d) : ℝ :=
  sInf (Set.range fun q : Space d => b (x - q) + ‖q‖ ^ 2 / (2 * ε))

/-- Nonnegative functions have nonnegative inf-convolution, bounded above by
the original function. -/
theorem generalInfConvolution_bounds {b : Space d → ℝ} (hb : ∀ x, 0 ≤ b x)
    {ε : ℝ} (hε : 0 < ε) (x : Space d) :
    0 ≤ generalInfConvolution b ε x ∧ generalInfConvolution b ε x ≤ b x := by
  have hl : BddBelow (Set.range fun q : Space d => b (x - q) + ‖q‖ ^ 2 / (2 * ε)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    have := hb (x - q)
    positivity
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q, rfl⟩
    have := hb (x - q)
    positivity
  · exact (csInf_le hl (Set.mem_range_self (0 : Space d))).trans (by simp)

/-- A lower semicontinuous nonnegative function has a minimizer in the
quadratic inf-convolution at every point. -/
theorem generalInfConvolution_exists_minimizer {b : Space d → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hlsc : LowerSemicontinuous b)
    {ε : ℝ} (hε : 0 < ε) (x : Space d) :
    ∃ q : Space d, generalInfConvolution b ε x = b (x - q) + ‖q‖ ^ 2 / (2 * ε) := by
  let g : Space d → ℝ := fun q => b (x - q) + ‖q‖ ^ 2 / (2 * ε)
  let R : ℝ := 2 * ε * b x + 1
  have hR : 1 ≤ R := by dsimp [R]; have := hb x; nlinarith
  have hg : LowerSemicontinuous g := by
    have hb' : LowerSemicontinuous (fun q : Space d => b (x - q)) :=
      hlsc.comp (continuous_const.sub continuous_id)
    have hc : Continuous (fun q : Space d => ‖q‖ ^ 2 / (2 * ε)) :=
      (continuous_norm.pow 2).div_const _
    exact hb'.add hc.lowerSemicontinuous
  have h0 : (0 : Space d) ∈ Metric.closedBall 0 R := by
    simpa using (show (0 : ℝ) ≤ R by linarith)
  obtain ⟨q, hq, hmin⟩ := (hg.lowerSemicontinuousOn _).exists_isMinOn ⟨0, h0⟩
    (isCompact_closedBall 0 R)
  have hq0 : g q ≤ b x := by
    have := hmin h0
    simpa [g] using this
  have hglobal : ∀ z, g q ≤ g z := by
    intro z
    by_cases hz : z ∈ Metric.closedBall 0 R
    · exact hmin hz
    · have hzR : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have hpos : 0 < 2 * ε := by positivity
      have hzsq : 2 * ε * b x ≤ ‖z‖ ^ 2 := by
        have := hb x
        dsimp [R] at hzR
        nlinarith [sq_nonneg (‖z‖ - 1)]
      have hzcost : b x ≤ ‖z‖ ^ 2 / (2 * ε) := (le_div_iff₀ hpos).2 (by nlinarith)
      have hbz := hb (x - z)
      dsimp [g]
      linarith
  refine ⟨q, ?_⟩
  unfold generalInfConvolution
  apply le_antisymm
  · exact csInf_le ⟨g q, by rintro _ ⟨z, rfl⟩; exact hglobal z⟩ (Set.mem_range_self q)
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hglobal z)

/-- Every minimizing displacement is bounded in terms of the original value. -/
theorem generalInfConvolution_minimizer_sq_le {b : Space d → ℝ}
    (hb : ∀ x, 0 ≤ b x) {ε : ℝ} (hε : 0 < ε) {x q : Space d}
    (hq : generalInfConvolution b ε x = b (x - q) + ‖q‖ ^ 2 / (2 * ε)) :
    ‖q‖ ^ 2 ≤ 2 * ε * b x := by
  have hu := (generalInfConvolution_bounds hb hε x).2
  have hp : 0 < 2 * ε := by positivity
  have hqcost : ‖q‖ ^ 2 / (2 * ε) ≤ b x := by
    rw [hq] at hu
    have := hb (x - q)
    linarith
  have := (div_le_iff₀ hp).mp hqcost
  nlinarith

/-- The quadratic centered at any competitor is a global upper support for the
inf-convolution. -/
theorem generalInfConvolution_le_competitor {b : Space d → ℝ}
    (hb : ∀ x, 0 ≤ b x) {ε : ℝ} (hε : 0 < ε) (x q : Space d) :
    generalInfConvolution b ε x ≤ b (x - q) + ‖q‖ ^ 2 / (2 * ε) := by
  unfold generalInfConvolution
  apply csInf_le _ (Set.mem_range_self q)
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  have := hb (x - z)
  positivity

end ParetoPeeling.HigherDim

open Set Filter
open scoped Topology

namespace ParetoPeeling.HigherDim

variable {d : ℕ}

/-- A uniform bound on the original function bounds every minimizing
displacement uniformly. -/
theorem generalInfConvolution_minimizer_norm_le {b : Space d → ℝ} (hb : ∀ x, 0 ≤ b x)
    {B ε : ℝ} (hB : ∀ x, b x ≤ B) (hε : 0 < ε) {x q : Space d}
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
theorem generalInfConvolution_sub_le {b : Space d → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hlsc : LowerSemicontinuous b)
    {B ε : ℝ} (hB : ∀ x, b x ≤ B) (hε : 0 < ε) (x y : Space d) :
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
theorem generalInfConvolution_continuous {b : Space d → ℝ}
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

end ParetoPeeling.HigherDim
