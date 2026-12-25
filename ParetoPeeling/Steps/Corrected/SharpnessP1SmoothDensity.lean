import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothCutoff

/-! # Smooth core-and-walls density -/

open Set Filter
open scoped ContDiff Topology

namespace ParetoPeeling

/-- Smooth density equal to one on the core and walls, with background `η`. -/
noncomputable def sharpnessP1_smoothDensity (ε η R D : ℝ) (x : Plane) : ℝ :=
  η + (1 - η) * (1 -
    (1 - sharpnessP1_rectangleCutoff ε (-R) 1 (-1) R x) *
    (1 - sharpnessP1_rectangleCutoff ε (-3 * D) (-2 * D) (2 * D) (3 * D) x) *
    (1 - sharpnessP1_rectangleCutoff ε (2 * D) (3 * D) (-3 * D) (-2 * D) x))

theorem sharpnessP1_smoothDensity_contDiff (ε η R D : ℝ) :
    ContDiff ℝ ∞ (sharpnessP1_smoothDensity ε η R D) := by
  unfold sharpnessP1_smoothDensity
  have h1 := sharpnessP1_rectangleCutoff_contDiff ε (-R) 1 (-1) R
  have h2 := sharpnessP1_rectangleCutoff_contDiff ε (-3 * D) (-2 * D) (2 * D) (3 * D)
  have h3 := sharpnessP1_rectangleCutoff_contDiff ε (2 * D) (3 * D) (-3 * D) (-2 * D)
  exact contDiff_const.add (contDiff_const.mul
    (contDiff_const.sub (((contDiff_const.sub h1).mul (contDiff_const.sub h2)).mul (contDiff_const.sub h3))))

theorem sharpnessP1_smoothDensity_bounds {ε η R D : ℝ} (hη1 : η ≤ 1)
    (x : Plane) : η ≤ sharpnessP1_smoothDensity ε η R D x ∧
      sharpnessP1_smoothDensity ε η R D x ≤ 1 := by
  have h1 := sharpnessP1_rectangleCutoff_bounds ε (-R) 1 (-1) R x
  have h2 := sharpnessP1_rectangleCutoff_bounds ε (-3 * D) (-2 * D) (2 * D) (3 * D) x
  have h3 := sharpnessP1_rectangleCutoff_bounds ε (2 * D) (3 * D) (-3 * D) (-2 * D) x
  set a := 1 - sharpnessP1_rectangleCutoff ε (-R) 1 (-1) R x with ha
  set b := 1 - sharpnessP1_rectangleCutoff ε (-3 * D) (-2 * D) (2 * D) (3 * D) x with hb
  set c := 1 - sharpnessP1_rectangleCutoff ε (2 * D) (3 * D) (-3 * D) (-2 * D) x with hc
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hab1 : a * b ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hb0]
  have habc : 0 ≤ a * b * c := mul_nonneg hab hc0
  have habc1 : a * b * c ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab1) hc0]
  change η ≤ η + (1 - η) * (1 - a * b * c) ∧ η + (1 - η) * (1 - a * b * c) ≤ 1
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hη1) (sub_nonneg.mpr habc1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hη1) habc]

theorem sharpnessP1_smoothDensity_eq_one {ε η R D : ℝ} (hε : 0 < ε)
    {x : Plane} (hx : x ∈ sharpnessCore R ∪ sharpnessWallPlus D ∪ sharpnessWallMinus D) :
    sharpnessP1_smoothDensity ε η R D x = 1 := by
  rcases hx with (hx | hx) | hx
  · have h : sharpnessP1_rectangleCutoff ε (-R) 1 (-1) R x = 1 := by
      apply sharpnessP1_rectangleCutoff_eq_one hε
      simpa only [sharpnessCore, rect, pt_zero, pt_one] using hx
    unfold sharpnessP1_smoothDensity
    rw [h]
    ring
  · have h : sharpnessP1_rectangleCutoff ε (-3 * D) (-2 * D) (2 * D) (3 * D) x = 1 := by
      apply sharpnessP1_rectangleCutoff_eq_one hε
      simpa only [sharpnessWallPlus, rect, pt_zero, pt_one] using hx
    unfold sharpnessP1_smoothDensity
    rw [h]
    ring
  · have h : sharpnessP1_rectangleCutoff ε (2 * D) (3 * D) (-3 * D) (-2 * D) x = 1 := by
      apply sharpnessP1_rectangleCutoff_eq_one hε
      simpa only [sharpnessWallMinus, rect, pt_zero, pt_one] using hx
    unfold sharpnessP1_smoothDensity
    rw [h]
    ring

theorem sharpnessP1_smoothDensity_eq_background {ε η R D : ℝ} {x : Plane}
    (h1 : sharpnessP1_rectangleCutoff ε (-R) 1 (-1) R x = 0)
    (h2 : sharpnessP1_rectangleCutoff ε (-3 * D) (-2 * D) (2 * D) (3 * D) x = 0)
    (h3 : sharpnessP1_rectangleCutoff ε (2 * D) (3 * D) (-3 * D) (-2 * D) x = 0) :
    sharpnessP1_smoothDensity ε η R D x = η := by
  unfold sharpnessP1_smoothDensity
  rw [h1, h2, h3]
  ring

/-- The smooth density is admissible on every domain when its background is
strictly positive and at most one. -/
theorem sharpnessP1_smoothDensity_admissible (U : Set Plane) {ε η R D : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    IsAdmissibleDensity U (sharpnessP1_smoothDensity ε η R D) := by
  refine ⟨⟨1, fun x _ => (sharpnessP1_smoothDensity_bounds hη1 x).2⟩,
    fun x _ => hη.trans_le (sharpnessP1_smoothDensity_bounds hη1 x).1, ?_⟩
  exact (sharpnessP1_smoothDensity_contDiff ε η R D).continuous.continuousOn

/-- The density is identically one in the local query ball. -/
theorem sharpnessP1_smoothDensity_eq_one_on_ball {ε η R D : ℝ}
    (hε : 0 < ε) (hR : 2 < R) {x : Plane}
    (hx : x ∈ Metric.ball (0 : Plane) (1 / 3 : ℝ)) :
    sharpnessP1_smoothDensity ε η R D x = 1 := by
  have hxnorm : ‖x‖ < (1 / 3 : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hx0 := abs_lt.mp ((abs_coord_le_norm x 0).trans_lt hxnorm)
  have hx1 := abs_lt.mp ((abs_coord_le_norm x 1).trans_lt hxnorm)
  apply sharpnessP1_smoothDensity_eq_one hε
  left; left
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Each point of the local query ball has a neighborhood on which the
sharpness density is constant. -/
theorem sharpnessP1_smoothDensity_locally_constant {ε η R D : ℝ}
    (hε : 0 < ε) (hR : 2 < R) {x : Plane}
    (hx : x ∈ Metric.ball (0 : Plane) (1 / 3 : ℝ)) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, sharpnessP1_smoothDensity ε η R D y =
      sharpnessP1_smoothDensity ε η R D x := by
  refine ⟨Metric.ball 0 (1 / 3 : ℝ), Metric.isOpen_ball.mem_nhds hx, ?_⟩
  intro y hy
  rw [sharpnessP1_smoothDensity_eq_one_on_ball hε hR hy,
    sharpnessP1_smoothDensity_eq_one_on_ball hε hR hx]

end ParetoPeeling
