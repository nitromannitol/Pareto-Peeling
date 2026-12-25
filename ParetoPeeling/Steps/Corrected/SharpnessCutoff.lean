import ParetoPeeling.Steps.Corrected.SharpnessDomain
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Smooth rectangular cutoffs for the sharpness density -/

open Set
open scoped ContDiff

namespace ParetoPeeling

/-- A compact coordinate rectangle admits a smooth cutoff equal to one on
the rectangle and zero outside any prescribed coordinate enlargement. -/
theorem sharpness_exists_rectangle_cutoff {a b c d ε : ℝ}
    (hab : a < b) (hcd : c < d) (hε : 0 < ε) :
    ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, a ≤ x 0 → x 0 ≤ b → c ≤ x 1 → x 1 ≤ d → f x = 1) ∧
      (∀ x, x 0 ≤ a - ε ∨ b + ε ≤ x 0 ∨ x 1 ≤ c - ε ∨ d + ε ≤ x 1 → f x = 0) := by
  let B₀ : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2, (b - a) / 2 + ε, by linarith, by linarith⟩
  let B₁ : ContDiffBump ((c + d) / 2) :=
    ⟨(d - c) / 2, (d - c) / 2 + ε, by linarith, by linarith⟩
  refine ⟨fun x => B₀ (x 0) * B₁ (x 1), ?_, ?_, ?_, ?_⟩
  · exact (B₀.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).mul
      (B₁.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)
  · intro x
    exact ⟨mul_nonneg B₀.nonneg B₁.nonneg,
      mul_le_one₀ B₀.le_one B₁.nonneg B₁.le_one⟩
  · intro x h0 h1 h2 h3
    dsimp only
    have h0' : x 0 ∈ Metric.closedBall ((a + b) / 2) B₀.rIn := by
      simp only [Metric.mem_closedBall, Real.dist_eq, B₀]
      rw [abs_le]
      constructor <;> linarith
    have h1' : x 1 ∈ Metric.closedBall ((c + d) / 2) B₁.rIn := by
      simp only [Metric.mem_closedBall, Real.dist_eq, B₁]
      rw [abs_le]
      constructor <;> linarith
    rw [B₀.one_of_mem_closedBall h0', B₁.one_of_mem_closedBall h1', one_mul]
  · intro x hx
    dsimp only
    have hzero₀ (h : x 0 ≤ a - ε ∨ b + ε ≤ x 0) : B₀ (x 0) = 0 := by
      apply B₀.zero_of_le_dist
      simp only [Real.dist_eq, B₀]
      rcases h with h | h
      · rw [abs_of_nonpos (by linarith : x 0 - (a + b) / 2 ≤ 0)]; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x 0 - (a + b) / 2)]; linarith
    have hzero₁ (h : x 1 ≤ c - ε ∨ d + ε ≤ x 1) : B₁ (x 1) = 0 := by
      apply B₁.zero_of_le_dist
      simp only [Real.dist_eq, B₁]
      rcases h with h | h
      · rw [abs_of_nonpos (by linarith : x 1 - (c + d) / 2 ≤ 0)]; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x 1 - (c + d) / 2)]; linarith
    rcases hx with h | h | h | h
    · rw [hzero₀ (Or.inl h), zero_mul]
    · rw [hzero₀ (Or.inr h), zero_mul]
    · rw [hzero₁ (Or.inl h), mul_zero]
    · rw [hzero₁ (Or.inr h), mul_zero]

/-- Three smooth cutoffs can be combined without increasing their range;
the resulting density equals one wherever any cutoff equals one and equals
the positive background where all three vanish. -/
theorem sharpness_combine_cutoffs {η : ℝ} (_hη : 0 < η) (hη1 : η < 1)
    (f₁ f₂ f₃ : Plane → ℝ) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (h₃ : ContDiff ℝ ∞ f₃) (hb₁ : ∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ 1)
    (hb₂ : ∀ x, 0 ≤ f₂ x ∧ f₂ x ≤ 1) (hb₃ : ∀ x, 0 ≤ f₃ x ∧ f₃ x ≤ 1) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, η ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, f₁ x = 1 ∨ f₂ x = 1 ∨ f₃ x = 1 → g x = 1) ∧
      (∀ x, f₁ x = 0 → f₂ x = 0 → f₃ x = 0 → g x = η) := by
  let g : Plane → ℝ := fun x => η + (1 - η) * (1 - (1 - f₁ x) * (1 - f₂ x) * (1 - f₃ x))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add (contDiff_const.mul
      (contDiff_const.sub (((contDiff_const.sub h₁).mul (contDiff_const.sub h₂)).mul
        (contDiff_const.sub h₃))))
  · intro x
    have h1 := hb₁ x
    have h2 := hb₂ x
    have h3 := hb₃ x
    have hq0 : 0 ≤ (1 - f₁ x) * (1 - f₂ x) * (1 - f₃ x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hq1 : (1 - f₁ x) * (1 - f₂ x) * (1 - f₃ x) ≤ 1 := by
      apply mul_le_one₀
      · apply mul_le_one₀ <;> linarith
      · linarith
      · linarith
    have hprod : 0 ≤ (1 - η) * (1 - (1 - f₁ x) * (1 - f₂ x) * (1 - f₃ x)) :=
      mul_nonneg (by linarith) (by linarith)
    have hupper : 0 ≤ (1 - η) * ((1 - f₁ x) * (1 - f₂ x) * (1 - f₃ x)) :=
      mul_nonneg (by linarith) hq0
    dsimp [g]
    constructor <;> nlinarith
  · intro x hx
    rcases hx with hx | hx | hx <;> simp [g, hx]
  · intro x h1 h2 h3
    simp [g, h1, h2, h3]

/-- Three coordinatewise enlarged boxes supporting the non-background part
of the smooth density. -/
def sharpnessEnlargedBoxes (R D ε : ℝ) : Set Plane :=
  {x | -R - ε < x 0 ∧ x 0 < 1 + ε ∧ -1 - ε < x 1 ∧ x 1 < R + ε} ∪
  {x | -3 * D - ε < x 0 ∧ x 0 < -2 * D + ε ∧
    2 * D - ε < x 1 ∧ x 1 < 3 * D + ε} ∪
  {x | 2 * D - ε < x 0 ∧ x 0 < 3 * D + ε ∧
    -3 * D - ε < x 1 ∧ x 1 < -2 * D + ε}

/-- The core and wall density for the convex-domain counterexample exists
with an arbitrarily small positive background. -/
theorem sharpness_exists_smooth_density {R D ε η : ℝ}
    (hR : 2 < R) (hD : 0 < D) (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, η ≤ g x ∧ g x ≤ 1) ∧
      (∀ x ∈ sharpnessCore R ∪ sharpnessWallPlus D ∪ sharpnessWallMinus D, g x = 1) ∧
      (∀ x ∉ sharpnessEnlargedBoxes R D ε, g x = η) := by
  obtain ⟨f₁, hc₁, hb₁, hone₁, hzero₁⟩ :=
    sharpness_exists_rectangle_cutoff (a := -R) (b := 1) (c := -1) (d := R) (ε := ε)
      (by linarith) (by linarith) hε
  obtain ⟨f₂, hc₂, hb₂, hone₂, hzero₂⟩ :=
    sharpness_exists_rectangle_cutoff (a := -3 * D) (b := -2 * D)
      (c := 2 * D) (d := 3 * D) (ε := ε) (by linarith) (by linarith) hε
  obtain ⟨f₃, hc₃, hb₃, hone₃, hzero₃⟩ :=
    sharpness_exists_rectangle_cutoff (a := 2 * D) (b := 3 * D)
      (c := -3 * D) (d := -2 * D) (ε := ε) (by linarith) (by linarith) hε
  obtain ⟨g, hg, hbounds, hone, hzero⟩ :=
    sharpness_combine_cutoffs hη hη1 f₁ f₂ f₃ hc₁ hc₂ hc₃ hb₁ hb₂ hb₃
  refine ⟨g, hg, hbounds, ?_, ?_⟩
  · intro x hx
    simp only [mem_union, sharpnessCore, sharpnessWallPlus, sharpnessWallMinus,
      mem_setOf_eq] at hx
    rcases hx with ((hx | hx) | hx)
    · exact hone x (Or.inl (hone₁ x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2))
    · exact hone x (Or.inr (Or.inl (hone₂ x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)))
    · exact hone x (Or.inr (Or.inr (hone₃ x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)))
  · intro x hx
    have h₁ : ¬ (-R - ε < x 0 ∧ x 0 < 1 + ε ∧ -1 - ε < x 1 ∧ x 1 < R + ε) := by
      intro h
      exact hx (Or.inl (Or.inl h))
    have h₂ : ¬ (-3 * D - ε < x 0 ∧ x 0 < -2 * D + ε ∧
        2 * D - ε < x 1 ∧ x 1 < 3 * D + ε) := by
      intro h
      exact hx (Or.inl (Or.inr h))
    have h₃ : ¬ (2 * D - ε < x 0 ∧ x 0 < 3 * D + ε ∧
        -3 * D - ε < x 1 ∧ x 1 < -2 * D + ε) := by
      intro h
      exact hx (Or.inr h)
    apply hzero x
    · apply hzero₁ x
      by_contra h
      push Not at h
      exact h₁ h
    · apply hzero₂ x
      by_contra h
      push Not at h
      exact h₂ h
    · apply hzero₃ x
      by_contra h
      push Not at h
      exact h₃ h

end ParetoPeeling
