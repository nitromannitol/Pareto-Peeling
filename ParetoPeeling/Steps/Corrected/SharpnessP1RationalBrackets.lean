import ParetoPeeling.Steps.Corrected.SharpnessP1MonotoneUniform

/-! # Rational brackets near local queries -/

open Set Filter
open scoped Topology

namespace ParetoPeeling

/-- Rational points of the coordinate square. -/
def sharpnessP1_rationalSquare : Set Plane :=
  {x | ∃ q r : ℚ, x = pt q r ∧ |(q : ℝ)| < 1 / 3 ∧ |(r : ℝ)| < 1 / 3}

/-- Rational coordinate brackets can be chosen arbitrarily close to each
point of the local ball, uniformly for all points in a small neighborhood. -/
theorem sharpnessP1_rational_brackets (f : Plane → ℝ) (hf : Continuous f)
    {x : Plane} (hx : x ∈ Metric.ball (0 : Plane) (1 / 4 : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ sharpnessP1_rationalSquare, ∃ b ∈ sharpnessP1_rationalSquare,
      ∃ T ∈ 𝓝 x, ∀ y ∈ T,
        (a 0 ≤ y 0 ∧ a 1 ≤ y 1) ∧ (y 0 ≤ b 0 ∧ y 1 ≤ b 1) ∧
        |f a - f y| < ε ∧ |f b - f y| < ε := by
  obtain ⟨ρ, hρ, hρf⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := x)) (ε / 2) (by positivity)
  let t : ℝ := min ρ (1 / 24) / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have htρ : 2 * t < ρ := by dsimp [t]; have := min_le_left ρ (1 / 24); linarith
  have ht24 : t < 1 / 24 := by dsimp [t]; have := min_le_right ρ (1 / 24); linarith
  have hxnorm : ‖x‖ < (1 / 4 : ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hx0 : |x 0| < (1 / 4 : ℝ) := (abs_coord_le_norm x 0).trans_lt hxnorm
  have hx1 : |x 1| < (1 / 4 : ℝ) := (abs_coord_le_norm x 1).trans_lt hxnorm
  obtain ⟨a0, ha0l, ha0u⟩ := exists_rat_btwn (show x 0 - t < x 0 - t / 2 by linarith)
  obtain ⟨a1, ha1l, ha1u⟩ := exists_rat_btwn (show x 1 - t < x 1 - t / 2 by linarith)
  obtain ⟨b0, hb0l, hb0u⟩ := exists_rat_btwn (show x 0 + t / 2 < x 0 + t by linarith)
  obtain ⟨b1, hb1l, hb1u⟩ := exists_rat_btwn (show x 1 + t / 2 < x 1 + t by linarith)
  let a : Plane := pt a0 a1
  let b : Plane := pt b0 b1
  have haQ : a ∈ sharpnessP1_rationalSquare := by
    refine ⟨a0, a1, rfl, ?_, ?_⟩ <;> rw [abs_lt] at hx0 hx1 ⊢ <;> constructor <;> linarith
  have hbQ : b ∈ sharpnessP1_rationalSquare := by
    refine ⟨b0, b1, rfl, ?_, ?_⟩ <;> rw [abs_lt] at hx0 hx1 ⊢ <;> constructor <;> linarith
  have hadist : dist a x < ρ := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (norm_le_abs_coord_add_abs_coord (a - x))
    simp only [PiLp.sub_apply, a, pt_zero, pt_one]
    have h0 : |(a0 : ℝ) - x 0| < t := by rw [abs_lt]; constructor <;> linarith
    have h1 : |(a1 : ℝ) - x 1| < t := by rw [abs_lt]; constructor <;> linarith
    linarith
  have hbdist : dist b x < ρ := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (norm_le_abs_coord_add_abs_coord (b - x))
    simp only [PiLp.sub_apply, b, pt_zero, pt_one]
    have h0 : |(b0 : ℝ) - x 0| < t := by rw [abs_lt]; constructor <;> linarith
    have h1 : |(b1 : ℝ) - x 1| < t := by rw [abs_lt]; constructor <;> linarith
    linarith
  have hfa := hρf hadist
  have hfb := hρf hbdist
  refine ⟨a, haQ, b, hbQ, Metric.ball x (t / 4), Metric.ball_mem_nhds x (by positivity), ?_⟩
  intro y hy
  have hydist : dist y x < t / 4 := hy
  have hy0 : |y 0 - x 0| < t / 4 := by
    exact lt_of_le_of_lt (by simpa only [Real.dist_eq] using PiLp.dist_apply_le y x 0) hydist
  have hy1 : |y 1 - x 1| < t / 4 := by
    exact lt_of_le_of_lt (by simpa only [Real.dist_eq] using PiLp.dist_apply_le y x 1) hydist
  have hyρ : dist y x < ρ := by linarith
  have hfy := hρf hyρ
  simp only [Real.dist_eq] at hfa hfb hfy
  rw [abs_lt] at hy0 hy1 hfa hfb hfy
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [a, pt_zero, pt_one]; constructor <;> linarith
  · simp only [b, pt_zero, pt_one]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

/-- Coordinatewise monotonicity and rational pointwise convergence imply
uniform convergence on compact subsets of the local ball. -/
theorem sharpnessP1_uniform_of_rational_monotone
    {K : Set Plane} (hK : IsCompact K)
    (hKb : K ⊆ Metric.ball (0 : Plane) (1 / 4 : ℝ))
    (F : ℕ → Plane → ℝ) (f : Plane → ℝ) (hf : Continuous f)
    (hmono : ∀ n a b, a 0 ≤ b 0 → a 1 ≤ b 1 → F n a ≤ F n b)
    (hpoint : ∀ q r : ℚ, |(q : ℝ)| < 1 / 3 → |(r : ℝ)| < 1 / 3 →
      Tendsto (fun n => F n (pt q r)) atTop (𝓝 (f (pt q r)))) :
    TendstoUniformlyOn F f atTop K := by
  apply sharpnessP1_uniform_of_monotone_brackets (Q := sharpnessP1_rationalSquare) hK
    (fun a b => a 0 ≤ b 0 ∧ a 1 ≤ b 1) F f
  · intro n a b hab
    exact hmono n a b hab.1 hab.2
  · rintro x ⟨q, r, rfl, hq, hr⟩
    exact hpoint q r hq hr
  · intro x hx ε hε
    obtain ⟨a, ha, b, hb, T, hT, h⟩ := sharpnessP1_rational_brackets f hf (hKb hx) ε hε
    exact ⟨a, ha, b, hb, T, nhdsWithin_le_nhds hT, h⟩

/-- The same compact uniform convergence result for coordinatewise
antitone functions. -/
theorem sharpnessP1_uniform_of_rational_antitone
    {K : Set Plane} (hK : IsCompact K)
    (hKb : K ⊆ Metric.ball (0 : Plane) (1 / 4 : ℝ))
    (F : ℕ → Plane → ℝ) (f : Plane → ℝ) (hf : Continuous f)
    (hanti : ∀ n a b, a 0 ≤ b 0 → a 1 ≤ b 1 → F n b ≤ F n a)
    (hpoint : ∀ q r : ℚ, |(q : ℝ)| < 1 / 3 → |(r : ℝ)| < 1 / 3 →
      Tendsto (fun n => F n (pt q r)) atTop (𝓝 (f (pt q r)))) :
    TendstoUniformlyOn F f atTop K := by
  apply sharpnessP1_uniform_of_monotone_brackets (Q := sharpnessP1_rationalSquare) hK
    (fun a b => b 0 ≤ a 0 ∧ b 1 ≤ a 1) F f
  · intro n a b hab
    exact hanti n b a hab.1 hab.2
  · rintro x ⟨q, r, rfl, hq, hr⟩
    exact hpoint q r hq hr
  · intro x hx ε hε
    obtain ⟨a, ha, b, hb, T, hT, h⟩ := sharpnessP1_rational_brackets f hf (hKb hx) ε hε
    refine ⟨b, hb, a, ha, T, nhdsWithin_le_nhds hT, ?_⟩
    intro y hy
    obtain ⟨hay, hyb, hfa, hfb⟩ := h y hy
    exact ⟨hyb, hay, hfb, hfa⟩

end ParetoPeeling
