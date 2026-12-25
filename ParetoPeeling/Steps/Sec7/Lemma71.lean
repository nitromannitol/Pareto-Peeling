import ParetoPeeling.Steps.Sec7.Lemma75
import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Proofs.Sec7.Nonzero

/-! # Steps of the proof of Lemma 7.1 (`lemma:degenerate-directions-dual-1`)

Lemma 7.1 (proof in Section 7.4): on an event of
probability one, if `ψ` touches `u_*` from below at `x₀ ∈ U`, `p ∈ 𝒩*`, `Dψ(x₀) ≠ 0` and
`⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0`, the product is `> 0`.

**No affine normalization.** The paper first maps `Q_p` to `[0, ∞)²` (Corollary 2.3) and uses
`min(ψ_{x₁}, ψ_{x₂}) ≥ 0` and a symmetry. Here the argument is run in the original coordinates, in the
frame `(e₁, e₂)` with `e₂ ∈ {v_p, w_p}` orthogonal to `g = Dψ(x₀)` and `e₁ = ±w_p`, resp. `±v_p`, with `⟨g, e₁⟩ > 0`;
the open quadrants of each of these four frames are the four cones `± int(Q_p)`, `± int(𝒬_p)`
(`isPeelingFrame_flat` and the symmetries `IsPeelingFrame.neg_left`, `IsPeelingFrame.swap`), so Lemma 7.5 in that
frame (`FrameGrowthAt`, from `frameGrowth_of_steps`) applies. Its event of probability one is intersected over the
countably many `p ∈ 𝒩*` (`PlanarNorm.countable_cornerSet`) and the four frames (implicit in the paper).

**The core** (`lemma71_core`), with `t = ψ(x₀) = u_*(x₀)`, `κ = ⟨g, e₁⟩ > 0`, `ε ∈ ℚ` small:
* Taylor: `ψ(x₀ + α e₁ + β e₂) ≥ t + κ α - M (|α| + |β|)²` (`exists_taylor_lower`, second order:
  the first-order expansion does not control the `ε²` scale);
* on the parallelogram `K = x₀ + {|α| ≤ 2ε², |β| ≤ 2ε}` (containing the paper's `x₀ ± 2R_ε`),
  `u_n ≥ (t - (C₁ + 1) ε²) √n` for `n` large, uniformly (compactness, `eventually_forall_lt_of_lt_lowerHalfRelaxedLimit`);
* **Repair.** The printed `y^+_{1,2} = x₀ + (2ε², ±4ε)` need not satisfy
  `ψ(y) ≥ t + cε²`: `ψ(x₀ + (2ε², ±4ε)) = t + (2ψ_{x₁} + 8ψ_{x₂x₂}) ε² + O(ε³)`, which is `< t` when
  `ψ_{x₂x₂}(x₀) < -ψ_{x₁}(x₀)/4`, for every small `ε`. Here `y^± = x₀ + L ε² e₁ ± 4ε e₂` with `L = (25M + 2)/κ + 1`,
  so `ψ(y^±) ≥ t + 2ε²` once `L ε ≤ 1`;
* four rational points `q` within `ε²/8` (in frame coordinates) of `x₀ + (±ε²/2) e₁ + (±ε/2) e₂` lie in the four
  quadrants of every point of `B(x₀, δ)`; Lemma 7.5 at `q` with `a = ε²`, `b = ε` (the box `q + [-ε², 0] × [-ε, ε]`
  lies in `K`) gives `u_n(q) ≥ min((t + ε²) √n, (t - (C₁+1) ε²) √n + c √(f(q) ε³ n))`, and
  `c √(f(q) ε³) ≥ (C₁ + 2) ε²` once `√ε ≤ c √(f(x₀)/2)/(C₁ + 2)` (the gain `ε^{3/2}` beats `ε²`). Here
  `ρ(f(q))` with `f(q) ≥ f(x₀)/2` is bounded below because `ρ(t) = c √t` is explicit
  (`lemma71_growth_at`);
* the frame monotonicity (Lemma 6.2 in height-value form) gives `u_n ≥ (t + ε²) √n` on `B(x₀, δ)`
  (`lemma71_ball`), so `u_*(x₀) ≥ t + ε² > t`, a contradiction.

`lemma71_of_steps` derives `Lemma71DualOneStmt` from the two steps of Lemma 7.5 (`Lemma75ConeLayerStep`,
`Lemma75CellCountStep`). The hypothesis `φ.HasBoundaryFacet` of the statement is not used.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Pointwise ENNReal

universe u

namespace ParetoPeeling

/-! ### Symmetries of peeling frames -/

lemma mem_vadd_frameQuadrant_neg_left {e₁ e₂ x y : Plane} {s t : ℝ} :
    y ∈ x +ᵥ frameQuadrant (-e₁) e₂ s t ↔ y ∈ x +ᵥ frameQuadrant e₁ e₂ (-s) t := by
  rw [mem_vadd_frameQuadrant, mem_vadd_frameQuadrant]
  constructor
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨-α, β, by linarith, h2, by rw [smul_neg, neg_smul]⟩
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨-α, β, by linarith, h2, by rw [smul_neg, neg_smul, neg_neg]⟩

lemma mem_vadd_frameQuadrant_swap {e₁ e₂ x y : Plane} {s t : ℝ} :
    y ∈ x +ᵥ frameQuadrant e₂ e₁ s t ↔ y ∈ x +ᵥ frameQuadrant e₁ e₂ t s := by
  rw [mem_vadd_frameQuadrant, mem_vadd_frameQuadrant]
  constructor
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨β, α, h2, h1, by rw [add_comm (α • e₂)]⟩
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨β, α, h2, h1, by rw [add_comm (α • e₁)]⟩

/-- Reversing the first vector of a peeling frame gives a peeling frame (the quadrants are permuted). -/
theorem IsPeelingFrame.neg_left {φ : PlanarNorm} {e₁ e₂ : Plane} (h : IsPeelingFrame φ e₁ e₂) :
    IsPeelingFrame φ (-e₁) e₂ := by
  intro A hA k x y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ r₁ r₂ r₃ r₄
  rw [mem_vadd_frameQuadrant_neg_left] at h₁ h₂ h₃ h₄
  rw [neg_neg] at h₃ h₄
  exact h A hA k x y₃ y₄ y₁ y₂ h₃ h₄ h₁ h₂ r₃ r₄ r₁ r₂

/-- Swapping the two vectors of a peeling frame gives a peeling frame. -/
theorem IsPeelingFrame.swap {φ : PlanarNorm} {e₁ e₂ : Plane} (h : IsPeelingFrame φ e₁ e₂) :
    IsPeelingFrame φ e₂ e₁ := by
  intro A hA k x y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ r₁ r₂ r₃ r₄
  rw [mem_vadd_frameQuadrant_swap] at h₁ h₂ h₃ h₄
  exact h A hA k x y₁ y₃ y₂ y₄ h₁ h₃ h₂ h₄ r₁ r₃ r₂ r₄

/-- For `p ∈ 𝒩*`, `(w_p, v_p)` is a peeling frame: `{α w_p + β v_p | α, β > 0} ⊆ int(Q_p)` and
`{α w_p + β v_p | α < 0 < β} ⊆ int(𝒬_p)` (eq. `eq:normball-facets`). -/
theorem isPeelingFrame_flat (hlayer : Lemma75ConeLayerStep) {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) : IsPeelingFrame φ (φ.flatW p) (φ.flatV p) := by
  have hC : 0 < cross (φ.flatW p) (φ.flatV p) := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  have e1 : ∀ α β : ℝ, cross (φ.flatV p) (α • φ.flatW p + β • φ.flatV p) =
      -(α * cross (φ.flatW p) (φ.flatV p)) := by
    intro α β
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e2 : ∀ α β : ℝ, cross (φ.flatW p) (α • φ.flatW p + β • φ.flatV p) =
      β * cross (φ.flatW p) (φ.flatV p) := by
    intro α β
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hflat : ∀ α β : ℝ, 0 < α → 0 < β → α • φ.flatW p + β • φ.flatV p ∈ interior (φ.flatCone p) := by
    intro α β hα hβ
    apply Durier.setOf_cross_subset_interior_flatCone φ hp
    exact ⟨by rw [e1]; nlinarith, by rw [e2]; positivity⟩
  have hfacet : ∀ α β : ℝ, α < 0 → 0 < β → α • φ.flatW p + β • φ.flatV p ∈ interior (φ.facetCone p) := by
    intro α β hα hβ
    apply Durier.setOf_cross_subset_interior_facetCone φ hp
    exact ⟨by rw [e1]; nlinarith, by rw [e2]; positivity⟩
  have hneg : ∀ α β : ℝ, -(α • φ.flatW p + β • φ.flatV p) = (-α) • φ.flatW p + (-β) • φ.flatV p := by
    intro α β
    rw [neg_add, neg_smul, neg_smul]
  intro A hA k x y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ r₁ r₂ r₃ r₄
  obtain ⟨α₁, β₁, a₁, b₁, rfl⟩ := mem_vadd_frameQuadrant.1 h₁
  obtain ⟨α₂, β₂, a₂, b₂, rfl⟩ := mem_vadd_frameQuadrant.1 h₂
  obtain ⟨α₃, β₃, a₃, b₃, rfl⟩ := mem_vadd_frameQuadrant.1 h₃
  obtain ⟨α₄, β₄, a₄, b₄, rfl⟩ := mem_vadd_frameQuadrant.1 h₄
  refine hlayer φ A hA p hp k x _ _ _ _ ?_ ?_ ?_ ?_ r₁ r₄ r₃ r₂
  · exact Set.vadd_mem_vadd_set (hflat α₁ β₁ (by linarith) (by linarith))
  · refine Set.vadd_mem_vadd_set (Set.mem_neg.2 ?_)
    rw [hneg]
    exact hflat _ _ (by linarith) (by linarith)
  · exact Set.vadd_mem_vadd_set (hfacet α₃ β₃ (by linarith) (by linarith))
  · refine Set.vadd_mem_vadd_set (Set.mem_neg.2 ?_)
    rw [hneg]
    exact hfacet _ _ (by linarith) (by linarith)

/-- **Frame monotonicity** (Lemma 6.2 in height-value form): four points in the four quadrants of `x`
with heights `≥ c` force `u_A(x) ≥ c`. -/
theorem IsPeelingFrame.le_heightReal {φ : PlanarNorm} {e₁ e₂ : Plane} (hframe : IsPeelingFrame φ e₁ e₂)
    {A : Set Plane} (hA : A.Finite) {x y₁ y₂ y₃ y₄ : Plane}
    (h₁ : y₁ ∈ x +ᵥ frameQuadrant e₁ e₂ 1 1) (h₂ : y₂ ∈ x +ᵥ frameQuadrant e₁ e₂ 1 (-1))
    (h₃ : y₃ ∈ x +ᵥ frameQuadrant e₁ e₂ (-1) 1) (h₄ : y₄ ∈ x +ᵥ frameQuadrant e₁ e₂ (-1) (-1)) {c : ℝ}
    (hc₁ : c ≤ heightReal φ A y₁) (hc₂ : c ≤ heightReal φ A y₂) (hc₃ : c ≤ heightReal φ A y₃)
    (hc₄ : c ≤ heightReal φ A y₄) : c ≤ heightReal φ A x := by
  set m := min (min (height φ A y₁).toNat (height φ A y₂).toNat)
    (min (height φ A y₃).toNat (height φ A y₄).toNat) with hm
  have hcm : c ≤ m := by
    rw [hm]
    push_cast
    exact le_min (le_min hc₁ hc₂) (le_min hc₃ hc₄)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, Nat.cast_zero] at hcm
    exact hcm.trans (Nat.cast_nonneg _)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hy : ∀ y, k + 1 ≤ (height φ A y).toNat → PeelReady φ A k y := fun y hy =>
    Or.inr (by rw [← natCast_toNat_height hA y]; exact_mod_cast hy)
  have hx := hframe A hA k x y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ (hy _ (by omega)) (hy _ (by omega)) (hy _ (by omega))
    (hy _ (by omega))
  rw [← natCast_toNat_height hA x] at hx
  have hx' : k + 1 ≤ (height φ A x).toNat := by exact_mod_cast hx
  calc c ≤ m := hcm
    _ = ((k + 1 : ℕ) : ℝ) := by rw [hk]
    _ ≤ heightReal φ A x := by unfold heightReal; exact_mod_cast hx'

/-! ### Analytic tools -/

/-- **Second-order Taylor lower bound** for a smooth test function: there are `r > 0` and
`M ≥ 0` with `ψ(x₀ + h) ≥ ψ(x₀) + ⟨Dψ(x₀), h⟩ - M |h|²` for `|h| ≤ r` (the derivative is locally Lipschitz, and the
mean value inequality is applied to `ψ - Dψ(x₀)` on `B(x₀, |h|)`). -/
lemma exists_taylor_lower {ψ : Plane → ℝ} {x₀ : Plane} (hψ : IsSmoothTestFunctionAt ψ x₀) :
    ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ h : Plane, ‖h‖ ≤ r →
      ψ x₀ + ⟪gradient ψ x₀, h⟫_ℝ - M * ‖h‖ ^ 2 ≤ ψ (x₀ + h) := by
  obtain ⟨V, hV, hψV⟩ := hψ
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) x₀ :=
    (hψV.contDiffAt hV).fderiv_right (WithTop.coe_le_coe.2 le_top)
  obtain ⟨K, t, ht, hLip⟩ := hD1.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht (interior_mem_nhds.2 hV))
  refine ⟨ε / 2, half_pos hε, K, K.coe_nonneg, fun h hh => ?_⟩
  set F : Plane → ℝ := fun y => ψ y - fderiv ℝ ψ x₀ y with hF
  have hsub : Metric.closedBall x₀ ‖h‖ ⊆ Metric.ball x₀ ε := fun y hy => by
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hdiff : ∀ y ∈ Metric.closedBall x₀ ‖h‖,
      HasFDerivWithinAt F (fderiv ℝ ψ y - fderiv ℝ ψ x₀) (Metric.closedBall x₀ ‖h‖) y := by
    intro y hy
    have hyV : y ∈ interior V := (hball (hsub hy)).2
    have hdy : DifferentiableAt ℝ ψ y :=
      (hψV.contDiffAt (mem_interior_iff_mem_nhds.1 hyV)).differentiableAt (by simp)
    exact (hdy.hasFDerivAt.sub (fderiv ℝ ψ x₀).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall x₀ ‖h‖, ‖fderiv ℝ ψ y - fderiv ℝ ψ x₀‖ ≤ K * ‖h‖ := by
    intro y hy
    have hyt : y ∈ t := (hball (hsub hy)).1
    have hx₀t : x₀ ∈ t := (hball (Metric.mem_ball_self hε)).1
    have := hLip.dist_le_mul y hyt x₀ hx₀t
    rw [dist_eq_norm, dist_eq_norm] at this
    have hy' : ‖y - x₀‖ ≤ ‖h‖ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
    calc ‖fderiv ℝ ψ y - fderiv ℝ ψ x₀‖ ≤ K * ‖y - x₀‖ := this
      _ ≤ K * ‖h‖ := mul_le_mul_of_nonneg_left hy' K.coe_nonneg
  have hmv := (convex_closedBall x₀ ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbound
    (Metric.mem_closedBall_self (norm_nonneg h)) (show x₀ + h ∈ Metric.closedBall x₀ ‖h‖ by
      simp [dist_eq_norm])
  have hFeq : F (x₀ + h) - F x₀ = ψ (x₀ + h) - ψ x₀ - fderiv ℝ ψ x₀ h := by
    simp only [hF, map_add]
    ring
  have hgrad : ⟪gradient ψ x₀, h⟫_ℝ = fderiv ℝ ψ x₀ h := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hFeq, add_sub_cancel_left, Real.norm_eq_abs] at hmv
  have := (abs_le.1 hmv).1
  rw [hgrad]
  nlinarith

/-- The coordinates of a vector in a frame of unit vectors are bounded by `2/|e₁ × e₂|` times its norm. -/
lemma frame_coords_bound {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (v : Plane) :
    ∃ α β : ℝ, v = α • e₁ + β • e₂ ∧ |α| ≤ 2 / |cross e₁ e₂| * ‖v‖ ∧ |β| ≤ 2 / |cross e₁ e₂| * ‖v‖ := by
  have hC : 0 < |cross e₁ e₂| := abs_pos.2 he
  have hC' : |cross e₁ e₂| ≠ 0 := hC.ne'
  have hcr : ∀ x y : Plane, ‖y‖ = 1 → |cross x y| ≤ 2 * ‖x‖ := by
    intro x y hy
    have hx0 := abs_coord_le_norm x 0
    have hx1 := abs_coord_le_norm x 1
    have hy0 := abs_coord_le_norm y 0
    have hy1 := abs_coord_le_norm y 1
    rw [hy] at hy0 hy1
    have hA : |x 0 * y 1| ≤ ‖x‖ := by
      rw [abs_mul]
      calc |x 0| * |y 1| ≤ ‖x‖ * 1 := mul_le_mul hx0 hy1 (abs_nonneg _) (norm_nonneg _)
        _ = ‖x‖ := mul_one _
    have hB : |x 1 * y 0| ≤ ‖x‖ := by
      rw [abs_mul]
      calc |x 1| * |y 0| ≤ ‖x‖ * 1 := mul_le_mul hx1 hy0 (abs_nonneg _) (norm_nonneg _)
        _ = ‖x‖ := mul_one _
    unfold cross
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (x 0 * y 1), le_abs_self (x 0 * y 1), neg_abs_le (x 1 * y 0),
      le_abs_self (x 1 * y 0)]
  refine ⟨cross v e₂ / cross e₁ e₂, cross e₁ v / cross e₁ e₂, eq_cross_div_smul_add he v, ?_, ?_⟩
  · rw [abs_div, div_le_iff₀ hC]
    calc |cross v e₂| ≤ 2 * ‖v‖ := hcr v e₂ he₂
      _ = 2 / |cross e₁ e₂| * ‖v‖ * |cross e₁ e₂| := by field_simp
  · rw [abs_div, div_le_iff₀ hC]
    have hsw : cross e₁ v = -cross v e₁ := by unfold cross; ring
    calc |cross e₁ v| = |cross v e₁| := by rw [hsw, abs_neg]
      _ ≤ 2 * ‖v‖ := hcr v e₁ he₁
      _ = 2 / |cross e₁ e₂| * ‖v‖ * |cross e₁ e₂| := by field_simp

/-- `ℚ²` is dense. -/
lemma exists_rationalPoint_norm_sub_lt (x : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ q ∈ rationalPoints, ‖q - x‖ < r := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x 0 - r / 2 < x 0 + r / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x 1 - r / 2 < x 1 + r / 2 by linarith)
  refine ⟨pt a b, ⟨a, b, rfl⟩, ?_⟩
  calc ‖pt a b - x‖ ≤ |(pt a b - x) 0| + |(pt a b - x) 1| := norm_le_abs_coord_add_abs_coord _
    _ < r / 2 + r / 2 := by
        simp only [PiLp.sub_apply, pt_zero, pt_one]
        exact add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
    _ = r := by ring

/-- A rational point with prescribed frame coordinates up to `η`. -/
lemma exists_rationalPoint_frame {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (x₀ : Plane) (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ rationalPoints, ∃ α β : ℝ, q = x₀ + (α • e₁ + β • e₂) ∧ |α - a| < η ∧ |β - b| < η := by
  have hC : 0 < |cross e₁ e₂| := abs_pos.2 he
  have hC' : |cross e₁ e₂| ≠ 0 := hC.ne'
  obtain ⟨q, hq, hqd⟩ := exists_rationalPoint_norm_sub_lt (x₀ + (a • e₁ + b • e₂))
    (show 0 < |cross e₁ e₂| * η / 2 by positivity)
  obtain ⟨α', β', hv, hα', hβ'⟩ := frame_coords_bound he he₁ he₂ (q - (x₀ + (a • e₁ + b • e₂)))
  have hlt : 2 / |cross e₁ e₂| * ‖q - (x₀ + (a • e₁ + b • e₂))‖ < η := by
    calc 2 / |cross e₁ e₂| * ‖q - (x₀ + (a • e₁ + b • e₂))‖
        < 2 / |cross e₁ e₂| * (|cross e₁ e₂| * η / 2) := by gcongr
      _ = η := by field_simp
  refine ⟨q, hq, a + α', b + β', ?_, ?_, ?_⟩
  · have : q = (x₀ + (a • e₁ + b • e₂)) + (α' • e₁ + β' • e₂) := by rw [← hv]; abel
    rw [this, add_smul, add_smul]
    abel
  · rw [add_sub_cancel_left]
    exact hα'.trans_lt hlt
  · rw [add_sub_cancel_left]
    exact hβ'.trans_lt hlt

/-- The parallelograms of a frame are compact. -/
lemma isCompact_vadd_frameRect (x₀ e₁ e₂ : Plane) (a₁ a₂ b₁ b₂ : ℝ) :
    IsCompact (x₀ +ᵥ frameRect e₁ e₂ a₁ a₂ b₁ b₂) := by
  have heq : x₀ +ᵥ frameRect e₁ e₂ a₁ a₂ b₁ b₂ =
      (fun z : Plane => x₀ + (z 0 • e₁ + z 1 • e₂)) '' rect (pt a₁ b₁) (pt a₂ b₂) := by
    ext y
    rw [mem_vadd_frameRect]
    constructor
    · rintro ⟨α, β, h1, h2, h3, h4, rfl⟩
      exact ⟨pt α β, ⟨h1, h2, h3, h4⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨z 0, z 1, h1, h2, h3, h4, rfl⟩
  rw [heq]
  have hrect : IsCompact (rect (pt a₁ b₁) (pt a₂ b₂)) := by
    simpa using isCompact_vadd_rect 0 (pt a₁ b₁) (pt a₂ b₂)
  exact hrect.image (continuous_const.add (((continuous_coord 0).smul continuous_const).add
    ((continuous_coord 1).smul continuous_const)))

/-! ### The core of the proof -/

/-- **Growth at a rational point near `x₀`** (with the repair): if Lemma 7.5
holds in the frame for the realization `Y`, `q ∈ ℚ²` has frame coordinates `|α| ≤ 5ε²/8`, `|β| ≤ ε/2 + ε²/8`
around `x₀`, the heights are `> (t + ε²) √n` at `y^± = x₀ + L ε² e₁ ± 4ε e₂` and `> (t - (C₁+1) ε²) √n` on the
parallelogram `K`, and `(C₁ + 2)² ε ≤ c² f(x₀)/2`, then `u_n(q) ≥ (t + ε²) √n` for all large `n`. Lemma 7.5 is
applied at `q` with `a = ε²`, `b = ε`; its box lies in `K` and its gain `c √(f(q) ε³ n)` is `≥ (C₁ + 2) ε² √n`. -/
theorem lemma71_growth_at {φ : PlanarNorm} {e₁ e₂ : Plane} {c : ℝ} (hc : 0 < c) {U : Set Plane}
    {f : Plane → ℝ} {Y : ℕ → Set Plane} (hG : FrameGrowthAt φ U f Y e₁ e₂ c) {x₀ q yP yM : Plane}
    {ε : ℚ} {e t L C₁ γ r₂ α β : ℝ} (heps : (ε : ℝ) = e) (hε0 : 0 < ε) (hepos : 0 < e)
    (hesq : e ^ 2 ≤ e) (hLe2 : e ^ 2 ≤ L * e ^ 2) (hC₁ : 0 ≤ C₁) (hγ2 : γ ^ 2 = c ^ 2 * (f x₀ / 2))
    (hεγ : (C₁ + 2) ^ 2 * e ≤ γ ^ 2)
    (hyP : yP = x₀ + ((L * e ^ 2) • e₁ + (4 * e) • e₂))
    (hyM : yM = x₀ + ((L * e ^ 2) • e₁ + (-(4 * e)) • e₂))
    (hr₂U : ∀ y, ‖y - x₀‖ < r₂ → y ∈ U ∧ |f y - f x₀| < f x₀ / 4) (hεr₂ : 5 * e ≤ r₂)
    (hKnorm : ∀ y ∈ x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e), ‖y - x₀‖ ≤ 4 * e)
    (hKev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e),
      t - (C₁ + 1) * e ^ 2 < rescaledHeight φ n (Y n) y)
    (hYP : ∀ᶠ n : ℕ in atTop, t + e ^ 2 < rescaledHeight φ n (Y n) yP)
    (hYM : ∀ᶠ n : ℕ in atTop, t + e ^ 2 < rescaledHeight φ n (Y n) yM)
    (hq : q ∈ rationalPoints) (hqe : q = x₀ + (α • e₁ + β • e₂)) (hα : |α| ≤ 5 * e ^ 2 / 8)
    (hβ : |β| ≤ e / 2 + e ^ 2 / 8) :
    ∀ᶠ n : ℕ in atTop, (t + e ^ 2) * Real.sqrt n ≤ heightReal φ (Y n) q := by
  set K := x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e) with hK
  have he2pos : 0 < e ^ 2 := pow_pos hepos 2
  have hcast : ((ε ^ 2 : ℚ) : ℝ) = e ^ 2 := by push_cast; rw [heps]
  have hboxK : q +ᵥ frameRect e₁ e₂ (-(e ^ 2)) 0 (-e) e ⊆ K := by
    intro y hy
    obtain ⟨α', β', h1, h2, h3, h4, rfl⟩ := mem_vadd_frameRect.1 hy
    refine mem_vadd_frameRect.2 ⟨α + α', β + β', ?_, ?_, ?_, ?_, ?_⟩
    · linarith [neg_abs_le α]
    · linarith [le_abs_self α]
    · linarith [neg_abs_le β]
    · linarith [le_abs_self β]
    · rw [hqe, add_smul, add_smul]
      abel
  have hyPq : yP ∈ (q + e • e₂) +ᵥ frameQuadrant e₁ e₂ 1 1 := by
    refine mem_vadd_frameQuadrant.2 ⟨L * e ^ 2 - α, 4 * e - β - e, ?_, ?_, ?_⟩
    · linarith [le_abs_self α]
    · linarith [le_abs_self β]
    · rw [hyP, hqe]
      simp only [sub_smul]
      abel
  have hyMq : yM ∈ (q - e • e₂) +ᵥ frameQuadrant e₁ e₂ 1 (-1) := by
    refine mem_vadd_frameQuadrant.2 ⟨L * e ^ 2 - α, -(4 * e) - β + e, ?_, ?_, ?_⟩
    · linarith [le_abs_self α]
    · linarith [neg_abs_le β]
    · rw [hyM, hqe]
      simp only [sub_smul, add_smul, neg_smul]
      abel
  have hqK : q ∈ K := by
    rw [hqe]
    exact mem_vadd_frameRect.2 ⟨α, β, by linarith [neg_abs_le α], by linarith [le_abs_self α],
      by linarith [neg_abs_le β], by linarith [le_abs_self β], rfl⟩
  have hfq := (hr₂U q (by linarith [hKnorm q hqK])).2
  have hboxf : q +ᵥ frameRect e₁ e₂ (-(e ^ 2)) 0 (-e) e ⊆ {x | x ∈ U ∧ f q / 2 < f x} := by
    intro y hy
    have hyK := hboxK hy
    obtain ⟨hyU, hfy⟩ := hr₂U y (by linarith [hKnorm y hyK])
    refine ⟨hyU, ?_⟩
    have := abs_lt.1 hfy
    have := abs_lt.1 hfq
    linarith
  have hboxf' : q +ᵥ frameRect e₁ e₂ (-((ε ^ 2 : ℚ) : ℝ)) 0 (-((ε : ℚ) : ℝ)) ((ε : ℚ) : ℝ) ⊆
      {x | x ∈ U ∧ f q / 2 < f x} := by
    rw [hcast, heps]
    exact hboxf
  have hyPq' : yP ∈ (q + ((ε : ℚ) : ℝ) • e₂) +ᵥ frameQuadrant e₁ e₂ 1 1 := by rw [heps]; exact hyPq
  have hyMq' : yM ∈ (q - ((ε : ℚ) : ℝ) • e₂) +ᵥ frameQuadrant e₁ e₂ 1 (-1) := by rw [heps]; exact hyMq
  have hGq := hG q hq (ε ^ 2) ε (by positivity) hε0 hboxf' yP yM hyPq' hyMq'
  rw [hcast, heps] at hGq
  filter_upwards [hGq, hKev, hYP, hYM, eventually_ge_atTop 1] with n hn hK' hP' hM' hn1
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hconv : ∀ y : Plane, ∀ c' : ℝ, c' < rescaledHeight φ n (Y n) y →
      c' * Real.sqrt n < heightReal φ (Y n) y := by
    intro y c' h
    rwa [rescaledHeight_eq_div_sqrt, lt_div_iff₀ hsqn] at h
  have hPq := hconv yP _ hP'
  have hMq := hconv yM _ hM'
  have hs : (t - (C₁ + 1) * e ^ 2) * Real.sqrt n ≤
      sInf (heightReal φ (Y n) '' (q +ᵥ frameRect e₁ e₂ (-(e ^ 2)) 0 (-e) e)) := by
    apply le_csInf
    · exact ⟨_, q, mem_vadd_frameRect.2 ⟨0, 0, by linarith, le_rfl, by linarith, hepos.le, by simp⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hconv y _ (hK' y (hboxK hy))).le
  have hgain : (C₁ + 2) * e ^ 2 * Real.sqrt n ≤ c * Real.sqrt (f q * e ^ 2 * e * n) := by
    have hfq' : f x₀ / 2 ≤ f q := by have := abs_lt.1 hfq; linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : ((C₁ + 2) * e ^ 2 * Real.sqrt n) ^ 2 ≤ c ^ 2 * (f q * e ^ 2 * e * n) := by
      calc ((C₁ + 2) * e ^ 2 * Real.sqrt n) ^ 2 = (C₁ + 2) ^ 2 * e * (e ^ 3 * n) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hn0]
            ring
        _ ≤ γ ^ 2 * (e ^ 3 * n) := mul_le_mul_of_nonneg_right hεγ (by positivity)
        _ ≤ c ^ 2 * f q * (e ^ 3 * n) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hγ2]
            exact mul_le_mul_of_nonneg_left hfq' (sq_nonneg c)
        _ = c ^ 2 * (f q * e ^ 2 * e * n) := by ring
    have hX : 0 ≤ (C₁ + 2) * e ^ 2 * Real.sqrt n := by positivity
    calc (C₁ + 2) * e ^ 2 * Real.sqrt n = Real.sqrt (((C₁ + 2) * e ^ 2 * Real.sqrt n) ^ 2) :=
          (Real.sqrt_sq hX).symm
      _ ≤ Real.sqrt (c ^ 2 * (f q * e ^ 2 * e * n)) := Real.sqrt_le_sqrt key
      _ = c * Real.sqrt (f q * e ^ 2 * e * n) := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  refine le_trans (le_min (le_min hPq.le hMq.le) ?_) hn
  have : (t + e ^ 2) * Real.sqrt n =
      (t - (C₁ + 1) * e ^ 2) * Real.sqrt n + (C₁ + 2) * e ^ 2 * Real.sqrt n := by ring
  rw [this]
  exact add_le_add hs hgain

/-- **The ball around `x₀`** ("by Lemma 7.5 and Lemma 6.2"): four points `q` with frame coordinates within
`η = ε²/8` of `(±ε²/2, ±ε/2)` around `x₀` lie in the four quadrants of every point of `B(x₀, |e₁ × e₂| η/2)`; if
`u_n(q) ≥ (t + ε²) √n` at the four, the frame monotonicity gives `ū_n ≥ t + ε²` on that ball. -/
theorem lemma71_ball {φ : PlanarNorm} {e₁ e₂ : Plane} (hframe : IsPeelingFrame φ e₁ e₂) (he : cross e₁ e₂ ≠ 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) {Y : ℕ → Set Plane} (hY : ∀ n, (Y n).Finite) {x₀ : Plane} {e t η : ℝ}
    (_hepos : 0 < e) (hesq : e ^ 2 ≤ e) (hη : η = e ^ 2 / 8)
    {q₁ q₂ q₃ q₄ : Plane} {α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : ℝ}
    (hq₁ : q₁ = x₀ + (α₁ • e₁ + β₁ • e₂)) (hq₂ : q₂ = x₀ + (α₂ • e₁ + β₂ • e₂))
    (hq₃ : q₃ = x₀ + (α₃ • e₁ + β₃ • e₂)) (hq₄ : q₄ = x₀ + (α₄ • e₁ + β₄ • e₂))
    (hα₁ : |α₁ - e ^ 2 / 2| < η) (hβ₁ : |β₁ - e / 2| < η)
    (hα₂ : |α₂ - e ^ 2 / 2| < η) (hβ₂ : |β₂ - -(e / 2)| < η)
    (hα₃ : |α₃ - -(e ^ 2 / 2)| < η) (hβ₃ : |β₃ - e / 2| < η)
    (hα₄ : |α₄ - -(e ^ 2 / 2)| < η) (hβ₄ : |β₄ - -(e / 2)| < η)
    (g₁ : ∀ᶠ n : ℕ in atTop, (t + e ^ 2) * Real.sqrt n ≤ heightReal φ (Y n) q₁)
    (g₂ : ∀ᶠ n : ℕ in atTop, (t + e ^ 2) * Real.sqrt n ≤ heightReal φ (Y n) q₂)
    (g₃ : ∀ᶠ n : ℕ in atTop, (t + e ^ 2) * Real.sqrt n ≤ heightReal φ (Y n) q₃)
    (g₄ : ∀ᶠ n : ℕ in atTop, (t + e ^ 2) * Real.sqrt n ≤ heightReal φ (Y n) q₄) :
    ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x₀‖ < |cross e₁ e₂| * η / 2 → t + e ^ 2 ≤ rescaledHeight φ n (Y n) z := by
  have hC : 0 < |cross e₁ e₂| := abs_pos.2 he
  have hC' : |cross e₁ e₂| ≠ 0 := hC.ne'
  have hα₁' := abs_lt.1 hα₁
  have hα₂' := abs_lt.1 hα₂
  have hα₃' := abs_lt.1 hα₃
  have hα₄' := abs_lt.1 hα₄
  have hβ₁' := abs_lt.1 hβ₁
  have hβ₂' := abs_lt.1 hβ₂
  have hβ₃' := abs_lt.1 hβ₃
  have hβ₄' := abs_lt.1 hβ₄
  filter_upwards [g₁, g₂, g₃, g₄, eventually_ge_atTop 1] with n h1 h2 h3 h4 hn1
  intro z hz
  obtain ⟨α', β', hz', hα', hβ'⟩ := frame_coords_bound he he₁ he₂ (z - x₀)
  have hlt : 2 / |cross e₁ e₂| * ‖z - x₀‖ < η := by
    calc 2 / |cross e₁ e₂| * ‖z - x₀‖ < 2 / |cross e₁ e₂| * (|cross e₁ e₂| * η / 2) := by gcongr
      _ = η := by field_simp
  have hα'' := abs_lt.1 (hα'.trans_lt hlt)
  have hβ'' := abs_lt.1 (hβ'.trans_lt hlt)
  have hzeq : z = x₀ + (α' • e₁ + β' • e₂) := by rw [← hz']; abel
  have hQ : ∀ (q : Plane) (α β s s' : ℝ), q = x₀ + (α • e₁ + β • e₂) → 0 < s * (α - α') →
      0 < s' * (β - β') → q ∈ z +ᵥ frameQuadrant e₁ e₂ s s' := by
    intro q α β s s' hq hs hs'
    refine mem_vadd_frameQuadrant.2 ⟨α - α', β - β', hs, hs', ?_⟩
    rw [hq, hzeq]
    simp only [sub_smul]
    abel
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hzh := hframe.le_heightReal (hY n)
    (hQ q₁ α₁ β₁ 1 1 hq₁ (by linarith) (by linarith))
    (hQ q₂ α₂ β₂ 1 (-1) hq₂ (by linarith) (by linarith))
    (hQ q₃ α₃ β₃ (-1) 1 hq₃ (by linarith) (by linarith))
    (hQ q₄ α₄ β₄ (-1) (-1) hq₄ (by linarith) (by linarith)) h1 h2 h3 h4
  rw [rescaledHeight_eq_div_sqrt, le_div_iff₀ hsqn]
  exact hzh

/-- **The core of the proof of Lemma 7.1** (with the repair), in a peeling
frame `(e₁, e₂)` of unit vectors with `⟨Dψ(x₀), e₂⟩ = 0 < ⟨Dψ(x₀), e₁⟩`, for one realization `Y` of the point sets
on which Lemma 7.5 holds in that frame: no smooth `ψ` touches `u_*` from below at `x₀ ∈ U`. -/
theorem lemma71_core {φ : PlanarNorm} {e₁ e₂ : Plane} (hframe : IsPeelingFrame φ e₁ e₂) (he : cross e₁ e₂ ≠ 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) {c : ℝ} (hc : 0 < c) {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hf : IsAdmissibleDensity U f) {Y : ℕ → Set Plane} (hY : ∀ n, (Y n).Finite)
    (hG : FrameGrowthAt φ U f Y e₁ e₂ c) {x₀ : Plane} (hx₀ : x₀ ∈ U) {ψ : Plane → ℝ}
    (hψ : IsSmoothTestFunctionAt ψ x₀)
    (htouch : TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (Y n)) x₀)
    (h₂ : ⟪gradient ψ x₀, e₂⟫_ℝ = 0) (h₁ : 0 < ⟪gradient ψ x₀, e₁⟫_ℝ) : False := by
  obtain ⟨r₀, hr₀, hle, heq⟩ := htouch
  obtain ⟨r₁, hr₁, M, hM, htay⟩ := exists_taylor_lower hψ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, ⟪gradient ψ x₀, e₁⟫_ℝ = κ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ψ x₀ = t := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκ ▸ h₁
  have hinner : ∀ α β : ℝ, ⟪gradient ψ x₀, α • e₁ + β • e₂⟫_ℝ = α * κ := by
    intro α β
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h₂, hκ]
    ring
  have hnorm : ∀ α β : ℝ, ‖α • e₁ + β • e₂‖ ≤ |α| + |β| := fun α β => by
    calc ‖α • e₁ + β • e₂‖ ≤ ‖α • e₁‖ + ‖β • e₂‖ := norm_add_le _ _
      _ = |α| + |β| := by
        rw [norm_smul, norm_smul, he₁, he₂, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
  have hpsi : ∀ α β : ℝ, |α| + |β| ≤ r₁ →
      t + α * κ - M * (|α| + |β|) ^ 2 ≤ ψ (x₀ + (α • e₁ + β • e₂)) := by
    intro α β hab
    have h1 := htay (α • e₁ + β • e₂) ((hnorm α β).trans hab)
    rw [hinner, ht] at h1
    have h2 : ‖α • e₁ + β • e₂‖ ^ 2 ≤ (|α| + |β|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm α β) 2
    have h3 := mul_le_mul_of_nonneg_left h2 hM
    linarith
  have hstar : ∀ α β : ℝ, |α| + |β| ≤ r₀ →
      (ψ (x₀ + (α • e₁ + β • e₂)) : EReal) ≤
        lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (Y n)) (x₀ + (α • e₁ + β • e₂)) := by
    intro α β hab
    apply hle
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (hnorm α β).trans hab
  -- the density near `x₀`
  have hfx₀ : 0 < f x₀ := hf.2.1 x₀ hx₀
  obtain ⟨r₂, hr₂, hr₂U⟩ : ∃ r₂ > 0, ∀ y, ‖y - x₀‖ < r₂ → y ∈ U ∧ |f y - f x₀| < f x₀ / 4 := by
    obtain ⟨ρ₁, hρ₁, hb1⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx₀)
    obtain ⟨ρ₂, hρ₂, hb2⟩ :=
      Metric.continuousAt_iff.1 (hf.2.2.continuousAt (hU.mem_nhds hx₀)) (f x₀ / 4) (by positivity)
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun y hy => ⟨hb1 ?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      exact hy.trans_le (min_le_left _ _)
    · have := hb2 (show dist y x₀ < ρ₂ by rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _))
      rwa [Real.dist_eq] at this
  -- constants
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ, C = 2 * κ + 16 * M := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (25 * M + 2) / κ + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    have : 0 ≤ (25 * M + 2) / κ := by positivity
    linarith
  have hLpos : 0 < L := by linarith
  have hκL : 25 * M + 2 ≤ κ * L := by
    have h' : κ * ((25 * M + 2) / κ) = 25 * M + 2 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hκpos.ne'
    rw [hL, mul_add, h']
    linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = c * Real.sqrt (f x₀ / 2) := ⟨_, rfl⟩
  have hγpos : 0 < γ := by rw [hγ]; positivity
  have hγ2 : γ ^ 2 = c ^ 2 * (f x₀ / 2) := by rw [hγ, mul_pow, Real.sq_sqrt (by positivity)]
  have hβpos : 0 < (γ / (C₁ + 2)) ^ 2 := by positivity
  -- the choice of `ε`
  obtain ⟨εmax, hεmaxdef⟩ : ∃ εmax : ℝ,
      εmax = min (min (min 1 (1 / L)) (min (r₀ / 5) (r₁ / 5))) (min (r₂ / 5) ((γ / (C₁ + 2)) ^ 2)) :=
    ⟨_, rfl⟩
  have hεmax : 0 < εmax := by
    rw [hεmaxdef]
    exact lt_min (lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) hβpos)
  obtain ⟨ε, hε0, hεlt⟩ := exists_rat_btwn hεmax
  have hε0' : (0 : ℚ) < ε := by exact_mod_cast hε0
  obtain ⟨e, heps⟩ : ∃ e : ℝ, (ε : ℝ) = e := ⟨_, rfl⟩
  rw [heps] at hε0 hεlt
  rw [hεmaxdef] at hεlt
  have hepos : 0 < e := hε0
  have hε1 : e ≤ 1 := hεlt.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεL : e ≤ 1 / L := hεlt.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεr₀ : e ≤ r₀ / 5 :=
    hεlt.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεr₁ : e ≤ r₁ / 5 :=
    hεlt.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεr₂ : e ≤ r₂ / 5 := hεlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεγ : e ≤ (γ / (C₁ + 2)) ^ 2 := hεlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεγ' : (C₁ + 2) ^ 2 * e ≤ γ ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)] at hεγ
    linarith
  have hLe : L * e ≤ 1 := by
    rw [le_div_iff₀ hLpos] at hεL
    linarith
  have hesq : e ^ 2 ≤ e := by nlinarith
  have he2pos : 0 < e ^ 2 := pow_pos hepos 2
  have hLe2 : L * e ^ 2 ≤ e := by nlinarith
  have hLe20 : 0 ≤ L * e ^ 2 := by positivity
  have hLe2' : e ^ 2 ≤ L * e ^ 2 := le_mul_of_one_le_left (sq_nonneg e) hL1
  -- the points `y^±` (repaired: shifted by `L ε²` along `e₁`)
  obtain ⟨yP, hyP⟩ : ∃ y : Plane, y = x₀ + ((L * e ^ 2) • e₁ + (4 * e) • e₂) := ⟨_, rfl⟩
  obtain ⟨yM, hyM⟩ : ∃ y : Plane, y = x₀ + ((L * e ^ 2) • e₁ + (-(4 * e)) • e₂) := ⟨_, rfl⟩
  have hpsiY : ∀ β : ℝ, |β| = 4 * e → t + 2 * e ^ 2 ≤ ψ (x₀ + ((L * e ^ 2) • e₁ + β • e₂)) := by
    intro β hβ
    have hs : |L * e ^ 2| + |β| ≤ 5 * e := by rw [abs_of_nonneg hLe20, hβ]; linarith
    have h1 := hpsi (L * e ^ 2) β (hs.trans (by linarith))
    have hsq : (|L * e ^ 2| + |β|) ^ 2 ≤ (5 * e) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    have h2 := mul_le_mul_of_nonneg_left hsq hM
    have h3 := mul_le_mul_of_nonneg_right hκL (sq_nonneg e)
    linarith
  have h4e : |4 * e| = 4 * e := abs_of_pos (by positivity)
  have h4e' : |(-(4 * e))| = 4 * e := by rw [abs_neg, h4e]
  have hYP : ∀ᶠ n : ℕ in atTop, t + e ^ 2 < rescaledHeight φ n (Y n) yP := by
    have h1 := hpsiY (4 * e) h4e
    have h2 := hstar (L * e ^ 2) (4 * e) (by rw [abs_of_nonneg hLe20, h4e]; linarith)
    rw [← hyP] at h1 h2
    exact eventually_lt_of_lt_lowerHalfRelaxedLimit (u := fun n => rescaledHeight φ n (Y n))
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) h2)
  have hYM : ∀ᶠ n : ℕ in atTop, t + e ^ 2 < rescaledHeight φ n (Y n) yM := by
    have h1 := hpsiY (-(4 * e)) h4e'
    have h2 := hstar (L * e ^ 2) (-(4 * e)) (by rw [abs_of_nonneg hLe20, h4e']; linarith)
    rw [← hyM] at h1 h2
    exact eventually_lt_of_lt_lowerHalfRelaxedLimit (u := fun n => rescaledHeight φ n (Y n))
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) h2)
  -- the parallelogram `K` and the uniform lower bound on it
  have hKpt : ∀ y ∈ x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e),
      ∃ α β : ℝ, |α| ≤ 2 * e ^ 2 ∧ |β| ≤ 2 * e ∧ y = x₀ + (α • e₁ + β • e₂) := by
    intro y hy
    obtain ⟨α, β, h1, h2, h3, h4, rfl⟩ := mem_vadd_frameRect.1 hy
    exact ⟨α, β, abs_le.2 ⟨h1, h2⟩, abs_le.2 ⟨h3, h4⟩, rfl⟩
  have hKnorm : ∀ y ∈ x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e),
      ‖y - x₀‖ ≤ 4 * e := by
    intro y hy
    obtain ⟨α, β, hα, hβ, rfl⟩ := hKpt y hy
    rw [add_sub_cancel_left]
    have := hnorm α β
    linarith
  have hKstar : ∀ y ∈ x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e),
      ((t - (C₁ + 1) * e ^ 2 : ℝ) : EReal) < lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (Y n)) y := by
    intro y hy
    obtain ⟨α, β, hα, hβ, rfl⟩ := hKpt y hy
    have hab : |α| + |β| ≤ 4 * e := by linarith
    have h1 := hpsi α β (by linarith)
    have h2 := hstar α β (by linarith)
    have hsq : (|α| + |β|) ^ 2 ≤ (4 * e) ^ 2 := pow_le_pow_left₀ (by positivity) hab 2
    have h3 := mul_le_mul_of_nonneg_left hsq hM
    have h4 : -(2 * e ^ 2) * κ ≤ α * κ := mul_le_mul_of_nonneg_right (by linarith [neg_abs_le α]) hκpos.le
    have h5 : (C₁ + 1) * e ^ 2 = 2 * κ * e ^ 2 + 16 * M * e ^ 2 + e ^ 2 := by rw [hC₁]; ring
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h2
    linarith
  have hKev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e),
      t - (C₁ + 1) * e ^ 2 < rescaledHeight φ n (Y n) y :=
    eventually_forall_lt_of_lt_lowerHalfRelaxedLimit (u := fun n => rescaledHeight φ n (Y n))
      (isCompact_vadd_frameRect _ _ _ _ _ _ _) hKstar
  -- four rational points around `x₀`
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = e ^ 2 / 8 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hb1 : ∀ a a₀ : ℝ, |a₀| = e ^ 2 / 2 → |a - a₀| < η → |a| ≤ 5 * e ^ 2 / 8 := by
    intro a a₀ h0 h
    have h1 := abs_lt.1 h
    have h2 := abs_le.1 (le_of_eq h0)
    rw [abs_le]
    constructor <;> linarith
  have hb2 : ∀ b b₀ : ℝ, |b₀| = e / 2 → |b - b₀| < η → |b| ≤ e / 2 + e ^ 2 / 8 := by
    intro b b₀ h0 h
    have h1 := abs_lt.1 h
    have h2 := abs_le.1 (le_of_eq h0)
    rw [abs_le]
    constructor <;> linarith
  have hA1 : |e ^ 2 / 2| = e ^ 2 / 2 := abs_of_pos (by positivity)
  have hA2 : |-(e ^ 2 / 2)| = e ^ 2 / 2 := by rw [abs_neg, hA1]
  have hB1 : |e / 2| = e / 2 := abs_of_pos (by positivity)
  have hB2 : |-(e / 2)| = e / 2 := by rw [abs_neg, hB1]
  obtain ⟨q₁, hq₁, α₁, β₁, hq₁e, hα₁, hβ₁⟩ :=
    exists_rationalPoint_frame he he₁ he₂ x₀ (e ^ 2 / 2) (e / 2) hηpos
  obtain ⟨q₂, hq₂, α₂, β₂, hq₂e, hα₂, hβ₂⟩ :=
    exists_rationalPoint_frame he he₁ he₂ x₀ (e ^ 2 / 2) (-(e / 2)) hηpos
  obtain ⟨q₃, hq₃, α₃, β₃, hq₃e, hα₃, hβ₃⟩ :=
    exists_rationalPoint_frame he he₁ he₂ x₀ (-(e ^ 2 / 2)) (e / 2) hηpos
  obtain ⟨q₄, hq₄, α₄, β₄, hq₄e, hα₄, hβ₄⟩ :=
    exists_rationalPoint_frame he he₁ he₂ x₀ (-(e ^ 2 / 2)) (-(e / 2)) hηpos
  have hεr₂' : 5 * e ≤ r₂ := by linarith
  have g₁ := lemma71_growth_at hc hG heps hε0' hepos hesq hLe2' hC₁0 hγ2 hεγ' hyP hyM hr₂U hεr₂' hKnorm hKev
    hYP hYM hq₁ hq₁e (hb1 _ _ hA1 hα₁) (hb2 _ _ hB1 hβ₁)
  have g₂ := lemma71_growth_at hc hG heps hε0' hepos hesq hLe2' hC₁0 hγ2 hεγ' hyP hyM hr₂U hεr₂' hKnorm hKev
    hYP hYM hq₂ hq₂e (hb1 _ _ hA1 hα₂) (hb2 _ _ hB2 hβ₂)
  have g₃ := lemma71_growth_at hc hG heps hε0' hepos hesq hLe2' hC₁0 hγ2 hεγ' hyP hyM hr₂U hεr₂' hKnorm hKev
    hYP hYM hq₃ hq₃e (hb1 _ _ hA2 hα₃) (hb2 _ _ hB1 hβ₃)
  have g₄ := lemma71_growth_at hc hG heps hε0' hepos hesq hLe2' hC₁0 hγ2 hεγ' hyP hyM hr₂U hεr₂' hKnorm hKev
    hYP hYM hq₄ hq₄e (hb1 _ _ hA2 hα₄) (hb2 _ _ hB2 hβ₄)
  have hfinal := lemma71_ball hframe he he₁ he₂ hY hepos hesq hη hq₁e hq₂e hq₃e hq₄e hα₁ hβ₁ hα₂ hβ₂ hα₃ hβ₃
    hα₄ hβ₄ g₁ g₂ g₃ g₄
  have hδpos : 0 < |cross e₁ e₂| * η / 2 := by
    have : 0 < |cross e₁ e₂| := abs_pos.2 he
    positivity
  have hlim := le_lowerHalfRelaxedLimit_of_eventually (u := fun n => rescaledHeight φ n (Y n)) hδpos hfinal
  rw [← heq, ht] at hlim
  have := EReal.coe_le_coe_iff.1 hlim
  linarith

/-! ### Lemma 7.1 from its steps -/

/-- **Lemma 7.1 from its steps**: the event of
probability one is the intersection, over the countably many `p ∈ 𝒩*` and the four frames `(±w_p, v_p)`,
`(±v_p, w_p)`, of the events of Lemma 7.5 in these frames, and of the a.s. finiteness of every `X_{nf}`. If the
product `⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0` vanished, one factor would vanish and the other would not (`Dψ(x₀) ≠ 0`
and `{w_p, v_p}` is a basis), and `lemma71_core` in the corresponding frame gives a contradiction. -/
theorem lemma71_of_steps (hlayer : Lemma75ConeLayerStep) (hcount : Lemma75CellCountStep.{u}) :
    Lemma71DualOneStmt.{u} := by
  intro φ U f _hφ hU hUb hf Ω _ P _ X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  have hcr : ∀ p ∈ φ.cornerSet, cross (φ.flatW p) (φ.flatV p) ≠ 0 ∧ cross (-φ.flatW p) (φ.flatV p) ≠ 0 ∧
      cross (φ.flatV p) (φ.flatW p) ≠ 0 ∧ cross (-φ.flatV p) (φ.flatW p) ≠ 0 := by
    intro p hp
    have hC : 0 < cross (φ.flatW p) (φ.flatV p) := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
    have e2 : cross (-φ.flatW p) (φ.flatV p) = -cross (φ.flatW p) (φ.flatV p) := by
      simp only [cross, PiLp.neg_apply]; ring
    have e3 : cross (φ.flatV p) (φ.flatW p) = -cross (φ.flatW p) (φ.flatV p) := by
      simp only [cross]; ring
    have e4 : cross (-φ.flatV p) (φ.flatW p) = cross (φ.flatW p) (φ.flatV p) := by
      simp only [cross, PiLp.neg_apply]; ring
    refine ⟨hC.ne', ?_, ?_, ?_⟩
    · rw [e2]; exact neg_ne_zero.2 hC.ne'
    · rw [e3]; exact neg_ne_zero.2 hC.ne'
    · rw [e4]; exact hC.ne'
  have hframes : ∀ p ∈ φ.cornerSet, ∀ᵐ ω ∂P,
      (∃ c > 0, FrameGrowthAt φ U f (fun n => X n ω) (φ.flatW p) (φ.flatV p) c) ∧
      (∃ c > 0, FrameGrowthAt φ U f (fun n => X n ω) (-φ.flatW p) (φ.flatV p) c) ∧
      (∃ c > 0, FrameGrowthAt φ U f (fun n => X n ω) (φ.flatV p) (φ.flatW p) c) ∧
      (∃ c > 0, FrameGrowthAt φ U f (fun n => X n ω) (-φ.flatV p) (φ.flatW p) c) := by
    intro p hp
    obtain ⟨c₁, c₂, c₃, c₄⟩ := hcr p hp
    have hF := isPeelingFrame_flat hlayer hp
    obtain ⟨k₁, hk₁, H₁⟩ := frameGrowth_of_steps hcount hF c₁
    obtain ⟨k₂, hk₂, H₂⟩ := frameGrowth_of_steps hcount hF.neg_left c₂
    obtain ⟨k₃, hk₃, H₃⟩ := frameGrowth_of_steps hcount hF.swap c₃
    obtain ⟨k₄, hk₄, H₄⟩ := frameGrowth_of_steps hcount hF.swap.neg_left c₄
    filter_upwards [H₁ U f hU hUb hf Ω P X hX, H₂ U f hU hUb hf Ω P X hX, H₃ U f hU hUb hf Ω P X hX,
      H₄ U f hU hUb hf Ω P X hX] with ω h1 h2 h3 h4
    exact ⟨⟨k₁, hk₁, h1⟩, ⟨k₂, hk₂, h2⟩, ⟨k₃, hk₃, h3⟩, ⟨k₄, hk₄, h4⟩⟩
  have hall := (ae_ball_iff φ.countable_cornerSet).2 hframes
  filter_upwards [hfin, hall] with ω hfinω hallω
  intro x₀ hx₀ p hp ψ hψ htouch hg0 hprod
  by_contra hneg
  have hb := φ.isFlatConeBasis_flatW_flatV hp
  have hC : 0 < cross (φ.flatW p) (φ.flatV p) := hb.2.2.1
  have hw1 : ‖φ.flatW p‖ = 1 := hb.1
  have hv1 : ‖φ.flatV p‖ = 1 := hb.2.1
  have hz : ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ = 0 :=
    le_antisymm (not_lt.1 hneg) hprod
  have hboth : ¬ (⟪gradient ψ x₀, φ.flatW p⟫_ℝ = 0 ∧ ⟪gradient ψ x₀, φ.flatV p⟫_ℝ = 0) := by
    rintro ⟨hw, hv⟩
    apply hg0
    rw [inner_eq_coord] at hw hv
    have h0 : gradient ψ x₀ 0 * cross (φ.flatW p) (φ.flatV p) = 0 := by
      unfold cross
      linear_combination (φ.flatV p 1) * hw - (φ.flatW p 1) * hv
    have h1 : gradient ψ x₀ 1 * cross (φ.flatW p) (φ.flatV p) = 0 := by
      unfold cross
      linear_combination (φ.flatW p 0) * hv - (φ.flatV p 0) * hw
    refine plane_ext_iff.2 ⟨?_, ?_⟩
    · simpa [hC.ne'] using h0
    · simpa [hC.ne'] using h1
  obtain ⟨⟨k₁, hk₁, H₁⟩, ⟨k₂, hk₂, H₂⟩, ⟨k₃, hk₃, H₃⟩, ⟨k₄, hk₄, H₄⟩⟩ := hallω p hp
  obtain ⟨c₁, c₂, c₃, c₄⟩ := hcr p hp
  have hF := isPeelingFrame_flat hlayer hp
  rcases mul_eq_zero.1 hz with hv | hw
  · have hw0 : ⟪gradient ψ x₀, φ.flatW p⟫_ℝ ≠ 0 := fun hw0 => hboth ⟨hw0, hv⟩
    rcases lt_or_gt_of_ne hw0 with hlt | hgt
    · exact lemma71_core hF.neg_left c₂ (by rw [norm_neg, hw1]) hv1 hk₂ hU hf hfinω H₂ hx₀ hψ htouch hv
        (by rw [inner_neg_right]; linarith)
    · exact lemma71_core hF c₁ hw1 hv1 hk₁ hU hf hfinω H₁ hx₀ hψ htouch hv hgt
  · have hv0 : ⟪gradient ψ x₀, φ.flatV p⟫_ℝ ≠ 0 := fun hv0 => hboth ⟨hw, hv0⟩
    rcases lt_or_gt_of_ne hv0 with hlt | hgt
    · exact lemma71_core hF.swap.neg_left c₄ (by rw [norm_neg, hv1]) hw1 hk₄ hU hf hfinω H₄ hx₀ hψ htouch hw
        (by rw [inner_neg_right]; linarith)
    · exact lemma71_core hF.swap c₃ hv1 hw1 hk₃ hU hf hfinω H₃ hx₀ hψ htouch hw hgt

end ParetoPeeling
