import ParetoPeeling.Steps.Thm81.ComparisonSteps

/-! # Theorem 8.1: the cone Taylor bound of the cone-gap test (sub-step of the cone-gap lemma)

The Taylor estimate in the proof of the cone-gap lemma: at a
point `x` where a smooth test function `ψ` has gradient `G` strictly negative on `K \ {0}`, the
values `ψ (c + q)` for centres `c` near `x` and small `q ∈ K` satisfy
`ψ (c + q) ≤ ψ c + (1 - ε) ⟪G, q⟫`. No probability is involved. -/

open MeasureTheory Filter Set
open scoped InnerProductSpace ContDiff

namespace ParetoPeeling.HigherDim

/-- The cone Taylor bound (`ConeGapPartTaylor`): for every dimension `d`, every smooth test
function `ψ` at `x`, every closed cone `K` on which `⟪∇ψ(x), ·⟫` is strictly negative off zero,
and every `ε > 0`, there is `r > 0` such that `ψ (c + q) ≤ ψ c + (1 - ε) ⟪∇ψ(x), q⟫` whenever
`dist c x < r`, `q ∈ K` and `‖q‖ < r`. -/
def ConeGapPartTaylor : Prop :=
  ∀ (d : ℕ) (ψ : Space d → ℝ) (x : Space d), IsSmoothTestFunctionAt ψ x →
    ∀ K : Set (Space d), IsClosed K → (∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K) →
      (∀ q ∈ K, q ≠ 0 → ⟪gradient ψ x, q⟫_ℝ < 0) →
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∀ c ∈ Metric.ball x r, ∀ q ∈ K, ‖q‖ < r →
          ψ (c + q) ≤ ψ c + (1 - ε) * ⟪gradient ψ x, q⟫_ℝ

/-- The gradient of a smooth test function is continuous at its test point. -/
theorem continuousAt_gradient_of_isSmoothTestFunctionAt {d : ℕ} {ψ : Space d → ℝ} {x : Space d}
    (hψ : IsSmoothTestFunctionAt ψ x) : ContinuousAt (gradient ψ) x := by
  obtain ⟨V, hV, hψV⟩ := hψ
  have h1 : ContDiffAt ℝ ∞ ψ x := hψV.contDiffAt hV
  have h2 : ContinuousAt (fderiv ℝ ψ) x := h1.continuousAt_fderiv (by simp)
  show ContinuousAt (fun y => (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ ψ y)) x
  exact (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.continuousAt.comp h2

/-- A uniform negativity constant for a vector on a closed cone: `γ ‖q‖ ≤ -⟪G, q⟫` on `K`. -/
theorem exists_cone_gap_const {d : ℕ} (G : Space d) (K : Set (Space d)) (hK : IsClosed K)
    (hcone : ∀ q ∈ K, ∀ t : ℝ, 0 ≤ t → t • q ∈ K)
    (hneg : ∀ q ∈ K, q ≠ 0 → ⟪G, q⟫_ℝ < 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ q ∈ K, γ * ‖q‖ ≤ -⟪G, q⟫_ℝ := by
  have hunit : ∀ q ∈ K, q ≠ 0 → ‖q‖⁻¹ • q ∈ K ∩ Metric.sphere (0 : Space d) 1 := by
    intro q hq hq0
    refine ⟨hcone q hq _ (inv_nonneg.mpr (norm_nonneg q)), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq0)]
  have hS : IsCompact (K ∩ Metric.sphere (0 : Space d) 1) :=
    (isCompact_sphere (0 : Space d) 1).inter_left hK
  rcases (K ∩ Metric.sphere (0 : Space d) 1).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun q hq => ?_⟩
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hmem := hunit q hq hq0
      simp [hempty] at hmem
  · have hcontf : Continuous fun q : Space d => -⟪G, q⟫_ℝ := by fun_prop
    obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hne hcontf.continuousOn
    have hq₀0 : q₀ ≠ 0 := by
      rintro rfl
      have h := hq₀.2
      rw [Metric.mem_sphere, dist_zero_right, norm_zero] at h
      exact zero_ne_one h
    have hpos : 0 < -⟪G, q₀⟫_ℝ := by linarith [hneg q₀ hq₀.1 hq₀0]
    refine ⟨-⟪G, q₀⟫_ℝ, hpos, fun q hq => ?_⟩
    by_cases hq0 : q = 0
    · simp [hq0]
    · have h1 := isMinOn_iff.mp hmin _ (hunit q hq hq0)
      simp only [real_inner_smul_right] at h1
      have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hn0 : ‖q‖ ≠ 0 := hn.ne'
      have h2 := mul_le_mul_of_nonneg_right h1 hn.le
      calc -⟪G, q₀⟫_ℝ * ‖q‖ ≤ -(‖q‖⁻¹ * ⟪G, q⟫_ℝ) * ‖q‖ := h2
        _ = -⟪G, q⟫_ℝ := by field_simp

/-- The cone Taylor bound holds: the mean value theorem along the segment from `c` to `c + q`,
with the gradient kept close to `∇ψ(x)` on a small ball. -/
theorem coneGapPartTaylor_holds : ConeGapPartTaylor := by
  intro d ψ x hψ K hK hcone hneg ε hε
  obtain ⟨γ, hγ, hgap⟩ := exists_cone_gap_const (gradient ψ x) K hK hcone hneg
  have hcontG : ContinuousAt (gradient ψ) x := continuousAt_gradient_of_isSmoothTestFunctionAt hψ
  obtain ⟨V, hV, hψV⟩ := hψ
  obtain ⟨ρ₁, hρ₁, hG⟩ := Metric.continuousAt_iff.mp hcontG (ε * γ / 2)
    (div_pos (mul_pos hε hγ) two_pos)
  obtain ⟨ρ₂, hρ₂, hballV⟩ := Metric.mem_nhds_iff.mp hV
  have hdiff : ∀ w ∈ Metric.ball x ρ₂, DifferentiableAt ℝ ψ w := fun w hw =>
    (hψV.differentiableOn (by simp)).differentiableAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) hballV)
  refine ⟨min (ρ₁ / 2) (ρ₂ / 2), lt_min (half_pos hρ₁) (half_pos hρ₂), ?_⟩
  intro c hc q hqK hqr
  have hcr : dist c x < min (ρ₁ / 2) (ρ₂ / 2) := hc
  have hm1 := min_le_left (ρ₁ / 2) (ρ₂ / 2)
  have hm2 := min_le_right (ρ₁ / 2) (ρ₂ / 2)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, dist (c + s • q) x < ρ₁ ∧ dist (c + s • q) x < ρ₂ := by
    intro s hs
    have hcq : dist (c + s • q) x ≤ dist c x + ‖q‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖c + s • q - x‖ = ‖(c - x) + s • q‖ := by congr 1; abel
        _ ≤ ‖c - x‖ + ‖s • q‖ := norm_add_le _ _
        _ ≤ ‖c - x‖ + ‖q‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          nlinarith [hs.2, norm_nonneg q]
    constructor <;> linarith
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => ψ (c + s • q)) (fderiv ℝ ψ (c + s • q) q) s := by
    intro s hs
    have hline : HasDerivAt (fun s : ℝ => c + s • q) q s := by
      simpa using ((hasDerivAt_id s).smul_const q).const_add c
    exact (hdiff _ (Metric.mem_ball.mpr (hseg s hs).2)).hasFDerivAt.comp_hasDerivAt s hline
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      fderiv ℝ ψ (c + s • q) q ≤ (1 - ε / 2) * ⟪gradient ψ x, q⟫_ℝ := by
    intro s hs
    have hGw : dist (gradient ψ (c + s • q)) (gradient ψ x) < ε * γ / 2 :=
      hG (Metric.mem_ball.mpr (hseg s hs).1)
    have hD : ‖gradient ψ (c + s • q) - gradient ψ x‖ ≤ ε * γ / 2 := by
      rw [← dist_eq_norm]; exact hGw.le
    have hcs : ⟪gradient ψ (c + s • q) - gradient ψ x, q⟫_ℝ ≤
        ‖gradient ψ (c + s • q) - gradient ψ x‖ * ‖q‖ := real_inner_le_norm _ _
    rw [inner_sub_left] at hcs
    have hfd : ⟪gradient ψ (c + s • q), q⟫_ℝ = fderiv ℝ ψ (c + s • q) q :=
      InnerProductSpace.toDual_symm_apply
    have hγq := hgap q hqK
    have h1 := mul_le_mul_of_nonneg_right hD (norm_nonneg q)
    have h2 := mul_le_mul_of_nonneg_left hγq (half_pos hε).le
    rw [← hfd]
    nlinarith
  have hcont : ContinuousOn (fun s : ℝ => ψ (c + s • q)) (Icc 0 1) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hseq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => ψ (c + s • q))
    (fun s : ℝ => fderiv ℝ ψ (c + s • q) q) zero_lt_one hcont
    (fun s hs => hderiv s (Ioo_subset_Icc_self hs))
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hseq
  have hb := hbound s (Ioo_subset_Icc_self hs)
  have hGq : ⟪gradient ψ x, q⟫_ℝ ≤ 0 := by
    have h := hgap q hqK
    nlinarith [mul_nonneg hγ.le (norm_nonneg q)]
  nlinarith [mul_nonneg hε.le (neg_nonneg.mpr hGq)]

end ParetoPeeling.HigherDim
