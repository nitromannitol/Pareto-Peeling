import ParetoPeeling.Proofs.Sec7.Nonzero
import ParetoPeeling.Proofs.Sec7.DualTwo

/-! # Lemma 7.1 (`lemma:degenerate-directions-dual-1`)

Lemma 7.1 (proof in Section 7.4): on an event of
probability one, if `ψ` touches `u_*` from below at `x₀ ∈ U`, `p ∈ 𝒩*`, `Dψ(x₀) ≠ 0` and
`⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0`, the product is `> 0`.

`lemma71_of_lemma75 (h75 : Lemma75UnidirectionalGrowthStmt) : Lemma71DualOneStmt`, from the printed Lemma 7.5
(normal form `Q_p = [0, ∞)²`, rational centres, arbitrary `ρ`), Corollary 2.3 (`cor23`), Lemma 6.2 (`lemma62`) and
Theorem 2.1 (`thm21`). This is a second route to Lemma 7.1, independent of `ParetoPeeling.lemma71`
(`ParetoPeeling.Proofs.Sec7.PlanarGrowth`, which uses the steps of the proof of Lemma 7.5 with their explicit `ρ`):
it shows that the printed statement of Lemma 7.5 suffices.

**Frames.** The argument is run in the original coordinates, in a frame `(e₁, e₂)` with `e₂ ∈ {±v_p, ±w_p}`
orthogonal to `g = Dψ(x₀)` and `⟨g, e₁⟩ > 0`: the frames `(w_p, v_p)` (corner `p`), `(-w_p, -v_p)` (corner `-p`),
`(v_p, w_p)` (corner `-p`) and `(-v_p, -w_p)` (corner `p`). Each has `𝒬_{p₀} = cone(e₂, -e₁)` for its corner `p₀`,
and its four open quadrants are the cones `± int(Q_p)`, `± int(𝒬_p)` (`isMonotoneFrame_flat`, `IsMonotoneFrame.neg`,
`IsMonotoneFrame.swap`). This replaces the two affine reductions (`Q_p = [0, ∞)²`, then
`min(ψ_{x₁}, ψ_{x₂}) ≥ 0`) and the symmetry (an orientation-reversing map changes the corner).

**Lemma 7.5 in a frame** (`Lemma71FrameGrowthStep`, proved from the printed Lemma 7.5 by
`lemma71FrameGrowthStep_of_lemma75`). For each rational centre `q` the affine map `S_q(x) = λ_q T(x - q)`, with
`T = L^{-1}` (`L(z) = z₁ e₁ + z₂ e₂`, eq. `eq:q-linear-map`) and `λ_q = (|det T|⁻¹ f(q))^{1/2}`, sends the
process to a Poisson process of intensity `n f̃`, `f̃ = λ_q⁻² |det T|⁻¹ f ∘ S_q⁻¹`, on `S_q(U)` with `f̃(0) = 1`, and the
heights for `φ` to the heights for the fixed norm `φ' = φ ∘ L` (Corollary 2.3; Pareto hulls are invariant under
`φ ↦ c φ` and under translations). The corner `p' = (⟨p₀, e₁⟩, ⟨p₀, e₂⟩)` of `φ'` has `Q_{p'} = [0, ∞)²`. Lemma 7.5
for `φ'` at the centre `0` gives the gain `ρ(1) √(a' b' n) = ρ(1) |det T|^{-1/2} √(f(q) a b n)` with
`a = a'/λ_q`, `b = b'/λ_q` (`a', b' ∈ ℚ` arbitrary, hence `a, b` in any prescribed intervals).
**A gap in `ρ`** (Lemma 7.1): the printed Lemma 7.5 gives an arbitrary positive `ρ` at
rational centres, so `ρ(f(q))` need not stay bounded below as `q → x₀`. The rescaling by `λ_q` evaluates `ρ` at the
single value `1` for every centre, so the printed statement suffices; no monotonicity of `ρ` is needed.

**The core** (`lemma71_core`), with `t = ψ(x₀) = u_*(x₀)`,
`κ = ⟨g, e₁⟩ > 0` and `ε > 0` small:
* Taylor: `ψ(x₀ + α e₁ + β e₂) ≥ t + κ α - M (|α| + |β|)²` (second order, `lemma72TaylorStep`);
* on the parallelogram `K = x₀ + {|α| ≤ 2ε², |β| ≤ 2ε}` (containing the paper's `x₀ ± 2R_ε`),
  `u_n ≥ (t - (C₁ + 1) ε²) √n` for `n` large, uniformly (compactness);
* **Repair.** The printed `y^+_{1,2} = x₀ + (2ε², ±4ε)` need not satisfy
  `ψ(y) ≥ t + cε²`: `ψ(x₀ + (2ε², ±4ε)) = t + (2ψ_{x₁} + 8ψ_{x₂x₂}) ε² + O(ε³)`, which is `< t` when
  `ψ_{x₂x₂}(x₀) < -ψ_{x₁}(x₀)/4`, for every small `ε`. Here `y^± = x₀ + L ε² e₁ ± 4ε e₂` with `L = (25M + 2)/κ + 1`,
  so `ψ(y^±) ≥ t + 2ε²` once `L ε ≤ 1`;
* four rational points `q` within `ε²/8` (in frame coordinates) of `x₀ + (±ε²/2) e₁ + (±ε/2) e₂` lie in the four
  quadrants of every point of a ball `B(x₀, δ)`; Lemma 7.5 at `q` with `a ∈ (ε²/2, ε²)`, `b ∈ (ε/2, ε)` gives
  `u_n(q) ≥ min((t + ε²) √n, (t - (C₁+1) ε²) √n + c √(f(q) ε³ n)/2)`, and `c √(f(q) ε³)/2 ≥ (C₁ + 2) ε²` once
  `√ε ≤ c √(f(x₀)/2)/(2(C₁ + 2))` (the gain `ε^{3/2}` beats `ε²`);
* the cone monotonicity (Lemma 6.2 in height-value form, `Lemma74ConeMonotoneStep`) gives
  `u_n ≥ (t + ε²) √n` on `B(x₀, δ)`, so `u_*(x₀) ≥ t + ε² > t`, a contradiction.

The event of probability one is the intersection over the countably many `p ∈ 𝒩*` and the four frames (implicit
in the paper). The hypothesis `φ.HasBoundaryFacet` of the statement is not used.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace Pointwise ENNReal

universe u

namespace ParetoPeeling

namespace DualOne

/-! ## Frames -/

/-- The parallelogram `{α e₁ + β e₂ | a₁ ≤ α ≤ a₂, b₁ ≤ β ≤ b₂}` of the frame `(e₁, e₂)`. In the coordinates of
`L^{-1}` (`L(z) = z₁ e₁ + z₂ e₂`, eq. `eq:q-linear-map`) it is the box
`[a₁, a₂] × [b₁, b₂]`, e.g. `[-a, 0] × [-b, b]` of Lemma 7.5. -/
def frameRect (e₁ e₂ : Plane) (a₁ a₂ b₁ b₂ : ℝ) : Set Plane :=
  {x | ∃ α β : ℝ, a₁ ≤ α ∧ α ≤ a₂ ∧ b₁ ≤ β ∧ β ≤ b₂ ∧ x = α • e₁ + β • e₂}

/-- The open quadrant `{α e₁ + β e₂ | s α > 0, t β > 0}` of the frame `(e₁, e₂)` (signs `s, t = ±1`). For the frames
of a corner `p ∈ 𝒩*` used here, the four quadrants are the cones `± int(Q_p)`, `± int(𝒬_p)` of Lemma 6.2 (ii) and of
Lemma 7.5. -/
def frameQuadrant (e₁ e₂ : Plane) (s t : ℝ) : Set Plane :=
  {x | ∃ α β : ℝ, 0 < s * α ∧ 0 < t * β ∧ x = α • e₁ + β • e₂}

lemma mem_vadd_frameQuadrant {e₁ e₂ x y : Plane} {s t : ℝ} :
    y ∈ x +ᵥ frameQuadrant e₁ e₂ s t ↔ ∃ α β : ℝ, 0 < s * α ∧ 0 < t * β ∧ y = x + (α • e₁ + β • e₂) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨α, β, h1, h2, h⟩
    exact ⟨α, β, h1, h2, by rw [← h]; abel⟩
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨α, β, h1, h2, by abel⟩

lemma mem_vadd_frameRect {e₁ e₂ x y : Plane} {a₁ a₂ b₁ b₂ : ℝ} :
    y ∈ x +ᵥ frameRect e₁ e₂ a₁ a₂ b₁ b₂ ↔
      ∃ α β : ℝ, a₁ ≤ α ∧ α ≤ a₂ ∧ b₁ ≤ β ∧ β ≤ b₂ ∧ y = x + (α • e₁ + β • e₂) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · rintro ⟨α, β, h1, h2, h3, h4, h⟩
    exact ⟨α, β, h1, h2, h3, h4, by rw [← h]; abel⟩
  · rintro ⟨α, β, h1, h2, h3, h4, rfl⟩
    exact ⟨α, β, h1, h2, h3, h4, by abel⟩

lemma mem_vadd_frameQuadrant_neg {e₁ e₂ x y : Plane} {s t : ℝ} :
    y ∈ x +ᵥ frameQuadrant (-e₁) (-e₂) s t ↔ y ∈ x +ᵥ frameQuadrant e₁ e₂ (-s) (-t) := by
  rw [mem_vadd_frameQuadrant, mem_vadd_frameQuadrant]
  constructor
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨-α, -β, by linarith, by linarith, by rw [smul_neg, smul_neg, neg_smul, neg_smul]⟩
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨-α, -β, by linarith, by linarith, by rw [smul_neg, smul_neg, neg_smul, neg_smul, neg_neg, neg_neg]⟩

lemma mem_vadd_frameQuadrant_swap {e₁ e₂ x y : Plane} {s t : ℝ} :
    y ∈ x +ᵥ frameQuadrant e₂ e₁ s t ↔ y ∈ x +ᵥ frameQuadrant e₁ e₂ t s := by
  rw [mem_vadd_frameQuadrant, mem_vadd_frameQuadrant]
  constructor
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨β, α, h2, h1, by rw [add_comm (α • e₂)]⟩
  · rintro ⟨α, β, h1, h2, rfl⟩
    exact ⟨β, α, h2, h1, by rw [add_comm (α • e₁)]⟩

lemma cross_neg_neg (x y : Plane) : cross (-x) (-y) = cross x y := by
  unfold cross
  simp only [PiLp.neg_apply]
  ring

lemma cross_swap (x y : Plane) : cross y x = -cross x y := by
  unfold cross
  ring

/-- A vector orthogonal to both vectors of a basis vanishes. -/
lemma eq_zero_of_inner_eq_zero {g w v : Plane} (hc : cross w v ≠ 0) (hw : ⟪g, w⟫_ℝ = 0) (hv : ⟪g, v⟫_ℝ = 0) :
    g = 0 := by
  rw [inner_eq_coord] at hw hv
  have h0 : g 0 * cross w v = 0 := by unfold cross; linear_combination v 1 * hw - w 1 * hv
  have h1 : g 1 * cross w v = 0 := by unfold cross; linear_combination w 0 * hv - v 0 * hw
  exact plane_ext_iff.2 ⟨by simpa using (mul_eq_zero.1 h0).resolve_right hc,
    by simpa using (mul_eq_zero.1 h1).resolve_right hc⟩

/-! ## Cone monotonicity in a frame -/

/-- `(e₁, e₂)` is a *monotone frame* for `φ`: four points, one in each open quadrant of the frame at `x`, with real
heights `≥ c` for a finite `A`, force `u_A(x) ≥ c` (Lemma 6.2 in height-value form).
-/
def IsMonotoneFrame (φ : PlanarNorm) (e₁ e₂ : Plane) : Prop :=
  ∀ (A : Set Plane), A.Finite → ∀ (x y₁ y₂ y₃ y₄ : Plane),
    y₁ ∈ x +ᵥ frameQuadrant e₁ e₂ 1 1 → y₂ ∈ x +ᵥ frameQuadrant e₁ e₂ 1 (-1) →
    y₃ ∈ x +ᵥ frameQuadrant e₁ e₂ (-1) 1 → y₄ ∈ x +ᵥ frameQuadrant e₁ e₂ (-1) (-1) →
    ∀ c : ℝ, c ≤ heightReal φ A y₁ → c ≤ heightReal φ A y₂ → c ≤ heightReal φ A y₃ → c ≤ heightReal φ A y₄ →
      c ≤ heightReal φ A x

/-- Reversing both vectors of a monotone frame gives a monotone frame (the quadrants are exchanged). -/
theorem IsMonotoneFrame.neg {φ : PlanarNorm} {e₁ e₂ : Plane} (h : IsMonotoneFrame φ e₁ e₂) :
    IsMonotoneFrame φ (-e₁) (-e₂) := by
  intro A hA x y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ c c₁ c₂ c₃ c₄
  rw [mem_vadd_frameQuadrant_neg] at h₁ h₂ h₃ h₄
  rw [neg_neg] at h₂ h₃ h₄
  exact h A hA x y₄ y₃ y₂ y₁ h₄ h₃ h₂ h₁ c c₄ c₃ c₂ c₁

/-- Swapping the two vectors of a monotone frame gives a monotone frame. -/
theorem IsMonotoneFrame.swap {φ : PlanarNorm} {e₁ e₂ : Plane} (h : IsMonotoneFrame φ e₁ e₂) :
    IsMonotoneFrame φ e₂ e₁ := by
  intro A hA x y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ c c₁ c₂ c₃ c₄
  rw [mem_vadd_frameQuadrant_swap] at h₁ h₂ h₃ h₄
  exact h A hA x y₁ y₃ y₂ y₄ h₁ h₃ h₂ h₄ c c₁ c₃ c₂ c₄

/-- For `p ∈ 𝒩*`, `(w_p, v_p)` is a monotone frame: `{α w_p + β v_p | α, β > 0} ⊆ int(Q_p)` and
`{α w_p + β v_p | α < 0 < β} ⊆ int(𝒬_p)` (eq. `eq:normball-facets`), and Lemma 6.2 in height-value
form (`Lemma74ConeMonotoneStep`). -/
theorem isMonotoneFrame_flat (hmono : Lemma74ConeMonotoneStep) {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) : IsMonotoneFrame φ (φ.flatW p) (φ.flatV p) := by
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
    exact ⟨by rw [e1]; exact neg_neg_of_pos (mul_pos hα hC), by rw [e2]; exact mul_pos hβ hC⟩
  have hfacet : ∀ α β : ℝ, α < 0 → 0 < β → α • φ.flatW p + β • φ.flatV p ∈ interior (φ.facetCone p) := by
    intro α β hα hβ
    apply Durier.setOf_cross_subset_interior_facetCone φ hp
    exact ⟨by rw [e1]; exact neg_pos.2 (mul_neg_of_neg_of_pos hα hC), by rw [e2]; exact mul_pos hβ hC⟩
  have hneg : ∀ α β : ℝ, -(α • φ.flatW p + β • φ.flatV p) = (-α) • φ.flatW p + (-β) • φ.flatV p := by
    intro α β
    rw [neg_add, neg_smul, neg_smul]
  intro A hA x y₁ y₂ y₃ y₄ h₁ h₂ h₃ h₄ c c₁ c₂ c₃ c₄
  obtain ⟨α₁, β₁, a₁, b₁, rfl⟩ := mem_vadd_frameQuadrant.1 h₁
  obtain ⟨α₂, β₂, a₂, b₂, rfl⟩ := mem_vadd_frameQuadrant.1 h₂
  obtain ⟨α₃, β₃, a₃, b₃, rfl⟩ := mem_vadd_frameQuadrant.1 h₃
  obtain ⟨α₄, β₄, a₄, b₄, rfl⟩ := mem_vadd_frameQuadrant.1 h₄
  have hmin := hmono φ A hA p hp x (x + (α₁ • φ.flatW p + β₁ • φ.flatV p))
    (x + (α₄ • φ.flatW p + β₄ • φ.flatV p)) (x + (α₃ • φ.flatW p + β₃ • φ.flatV p))
    (x + (α₂ • φ.flatW p + β₂ • φ.flatV p))
    (Set.vadd_mem_vadd_set (hflat α₁ β₁ (by linarith) (by linarith)))
    (Set.vadd_mem_vadd_set (Set.mem_neg.2 (by rw [hneg]; exact hflat _ _ (by linarith) (by linarith))))
    (Set.vadd_mem_vadd_set (hfacet α₃ β₃ (by linarith) (by linarith)))
    (Set.vadd_mem_vadd_set (Set.mem_neg.2 (by rw [hneg]; exact hfacet _ _ (by linarith) (by linarith))))
  exact le_heightReal_of_min_height_le hA hmin c₁ c₄ c₃ c₂

/-! ## Analytic tools -/

/-- **Uniform lower bound on a compact set** (eq. `eq:lower-half-relaxed`): if
`c < u_*` on a compact `K`, then for all large `n`, `c < u_n` on `K`. -/
lemma eventually_forall_lt_of_lt_lowerHalfRelaxedLimit {u : ℕ → Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    {c : ℝ} (h : ∀ z ∈ K, (c : EReal) < lowerHalfRelaxedLimit u z) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, c < u n y := by
  have hs : ∀ y ∈ K, {p : ℕ × Plane | c < u p.1 p.2} ∈ (atTop : Filter ℕ) ×ˢ nhds y := by
    intro y hy
    obtain ⟨δ, hδ, hlt⟩ := exists_lt_relaxedInf (h y hy)
    refine Filter.mem_of_superset (Filter.prod_mem_prod (eventually_one_le_and_inv_le (half_pos hδ))
      (Metric.ball_mem_nhds y (half_pos hδ))) ?_
    rintro ⟨n, z⟩ ⟨⟨hn, hinv⟩, hz⟩
    have hz' : ‖z - y‖ < δ / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have := hlt.trans_le (relaxedInf_le_coe hn (by linarith : ‖z - y‖ + (n : ℝ)⁻¹ ≤ δ))
    exact EReal.coe_lt_coe_iff.1 this
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall hs)
  filter_upwards [ht₁] with n hn y hy
  exact hsub (show (n, y) ∈ t₁ ×ˢ t₂ from ⟨hn, subset_of_mem_nhdsSet ht₂ hy⟩)

/-- The coordinates of a vector in a frame of unit vectors are bounded by `2/|e₁ × e₂|` times its norm. -/
lemma frame_coords_bound {e₁ e₂ : Plane} (he : cross e₁ e₂ ≠ 0) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (v : Plane) :
    ∃ α β : ℝ, v = α • e₁ + β • e₂ ∧ |α| ≤ 2 / |cross e₁ e₂| * ‖v‖ ∧ |β| ≤ 2 / |cross e₁ e₂| * ‖v‖ := by
  have hC : 0 < |cross e₁ e₂| := abs_pos.2 he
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

/-! ## Lemma 7.5 in a frame -/

/-- The conclusion of Lemma 7.5 in the frame `(e₁, e₂)` with growth constant `c` (`ρ(t) = c √t`), for one
realization `Y = (Y_n)_n` of the point sets (`Y_n = X_{nf}(ω)`): for `q ∈ ℚ²` and any intervals
`(a₀, a₁)`, `(b₀, b₁) ⊆ (0, ∞)` there are `a, b` in them such that, if `q + frameRect e₁ e₂ (-a) 0 (-b) b ⊆
{f > f(q)/2}`, `yP ∈ q + b e₂ + frameQuadrant (1, 1)`, `yM ∈ q - b e₂ + frameQuadrant (1, -1)` and `s` is the minimum
of `u_n = u_{Y_n}` over the parallelogram, then for all `n` large `u_n(q) ≥ min(u_n(yP), u_n(yM), s + c √(f(q) a b n))`
(eq. `eq:growth-estimate-result1`). -/
def FrameGrowthAt (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (Y : ℕ → Set Plane) (e₁ e₂ : Plane)
    (c : ℝ) : Prop :=
  ∀ q ∈ rationalPoints, ∀ a₀ a₁ b₀ b₁ : ℝ, 0 < a₀ → a₀ < a₁ → 0 < b₀ → b₀ < b₁ →
    ∃ a b : ℝ, a₀ < a ∧ a < a₁ ∧ b₀ < b ∧ b < b₁ ∧
      (q +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {x | x ∈ U ∧ f q / 2 < f x} →
        ∀ yP yM : Plane, yP ∈ (q + b • e₂) +ᵥ frameQuadrant e₁ e₂ 1 1 →
          yM ∈ (q - b • e₂) +ᵥ frameQuadrant e₁ e₂ 1 (-1) →
          ∀ᶠ n : ℕ in atTop,
            min (min (heightReal φ (Y n) yP) (heightReal φ (Y n) yM))
                (sInf (heightReal φ (Y n) '' (q +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b)) +
                  c * Real.sqrt (f q * a * b * n)) ≤
              heightReal φ (Y n) q)

end DualOne

/-- **Step of Lemma 7.1: Lemma 7.5 in a frame**.
For a corner `p₀ ∈ 𝒩*` and a frame `(e₁, e₂)` with `𝒬_{p₀} = {c e₂ - d e₁ | c, d ≥ 0}`, there is
`c > 0` such that, for every admissible `(U, f)` and Poisson processes `X_{nf}`, almost surely the conclusion of
Lemma 7.5 holds in the frame with `ρ(t) = c √t` (`DualOne.FrameGrowthAt`). Proved from the printed Lemma 7.5 by an
affine change of variables (`lemma71FrameGrowthStep_of_lemma75`). -/
def Lemma71FrameGrowthStep : Prop :=
  ∀ (φ : PlanarNorm) (p₀ e₁ e₂ : Plane), p₀ ∈ φ.cornerSet → cross e₁ e₂ ≠ 0 →
    φ.facetCone p₀ = {x | ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ x = c • e₂ - d • e₁} →
    ∃ c : ℝ, 0 < c ∧
      ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, DualOne.FrameGrowthAt φ U f (fun n => X n ω) e₁ e₂ c

namespace DualOne

/-! ## The core of the proof -/

/-- **One application of Lemma 7.5 near `x₀`**: if `u_n` is
eventually `> t - (C₁+1) ε²` (times `√n`) on the parallelogram `K = x₀ + {|α| ≤ 2ε², |β| ≤ 2ε}` where
`|f - f(x₀)| < f(x₀)/4`, `u_n > (t + ε²) √n` eventually at `y^± = x₀ + s e₁ ± 4ε e₂` (`s ≥ ε²`), and
`(C₁ + 2)² ε ≤ c² f(x₀)/8`, then at every rational `q = x₀ + α e₁ + β e₂` with `|α| ≤ 5ε²/8`, `|β| ≤ ε/2 + ε²/8`,
eventually `u_n(q) ≥ (t + ε²) √n` (Lemma 7.5 with `a ∈ (ε²/2, ε²)`, `b ∈ (ε/2, ε)`: the gain
`c √(f(q) a b n) ≥ (C₁ + 2) ε² √n`). -/
lemma growth_near {φ : PlanarNorm} {e₁ e₂ : Plane} {c : ℝ} (hc : 0 < c) {U : Set Plane} {f : Plane → ℝ}
    {Y : ℕ → Set Plane} (hG : FrameGrowthAt φ U f Y e₁ e₂ c) {x₀ : Plane} {e t C₁ s : ℝ}
    (hepos : 0 < e) (he1 : e ≤ 1) (hC₁ : 0 ≤ C₁) (hfx₀ : 0 < f x₀)
    (hgainc : (C₁ + 2) ^ 2 * e ≤ c ^ 2 * f x₀ / 8) (hs : e ^ 2 ≤ s)
    (hKf : ∀ y ∈ x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e),
      y ∈ U ∧ |f y - f x₀| < f x₀ / 4)
    (hKev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e),
      t - (C₁ + 1) * e ^ 2 < rescaledHeight φ n (Y n) y)
    (hYP : ∀ᶠ n : ℕ in atTop, t + e ^ 2 < rescaledHeight φ n (Y n) (x₀ + (s • e₁ + (4 * e) • e₂)))
    (hYM : ∀ᶠ n : ℕ in atTop, t + e ^ 2 < rescaledHeight φ n (Y n) (x₀ + (s • e₁ + (-(4 * e)) • e₂)))
    {q : Plane} {α β : ℝ} (hq : q ∈ rationalPoints) (hqe : q = x₀ + (α • e₁ + β • e₂))
    (hα : |α| ≤ 5 * e ^ 2 / 8) (hβ : |β| ≤ e / 2 + e ^ 2 / 8) :
    ∀ᶠ n : ℕ in atTop, (t + e ^ 2) * Real.sqrt n ≤ heightReal φ (Y n) q := by
  have hesq : e ^ 2 ≤ e := by rw [sq]; exact mul_le_of_le_one_left hepos.le he1
  have he2pos : 0 < e ^ 2 := pow_pos hepos 2
  set yP := x₀ + (s • e₁ + (4 * e) • e₂) with hyP
  set yM := x₀ + (s • e₁ + (-(4 * e)) • e₂) with hyM
  set K := x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e)
  obtain ⟨a, b, ha₀, ha₁, hb₀, hb₁, hGq⟩ := hG q hq (e ^ 2 / 2) (e ^ 2) (e / 2) e (by positivity)
    (by linarith) (by positivity) (by linarith)
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  have hboxK : q +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b ⊆ K := by
    intro y hy
    obtain ⟨α', β', h1, h2, h3, h4, rfl⟩ := mem_vadd_frameRect.1 hy
    refine mem_vadd_frameRect.2 ⟨α + α', β + β', ?_, ?_, ?_, ?_, ?_⟩
    · linarith [neg_abs_le α]
    · linarith [le_abs_self α]
    · linarith [neg_abs_le β]
    · linarith [le_abs_self β]
    · rw [hqe, add_smul, add_smul]
      abel
  have hyPq : yP ∈ (q + b • e₂) +ᵥ frameQuadrant e₁ e₂ 1 1 := by
    refine mem_vadd_frameQuadrant.2 ⟨s - α, 4 * e - β - b, ?_, ?_, ?_⟩
    · linarith [le_abs_self α]
    · linarith [le_abs_self β]
    · rw [hyP, hqe]
      simp only [sub_smul]
      abel
  have hyMq : yM ∈ (q - b • e₂) +ᵥ frameQuadrant e₁ e₂ 1 (-1) := by
    refine mem_vadd_frameQuadrant.2 ⟨s - α, -(4 * e) - β + b, ?_, ?_, ?_⟩
    · linarith [le_abs_self α]
    · linarith [neg_abs_le β]
    · rw [hyM, hqe]
      simp only [sub_smul, add_smul, neg_smul]
      abel
  have hqK : q ∈ K := by
    rw [hqe]
    exact mem_vadd_frameRect.2 ⟨α, β, by linarith [neg_abs_le α], by linarith [le_abs_self α],
      by linarith [neg_abs_le β], by linarith [le_abs_self β], rfl⟩
  have hfq := (hKf q hqK).2
  have hboxf : q +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b ⊆ {x | x ∈ U ∧ f q / 2 < f x} := by
    intro y hy
    obtain ⟨hyU, hfy⟩ := hKf y (hboxK hy)
    refine ⟨hyU, ?_⟩
    have := abs_lt.1 hfy
    have := abs_lt.1 hfq
    linarith
  have hGq' := hGq hboxf yP yM hyPq hyMq
  filter_upwards [hGq', hKev, hYP, hYM, eventually_ge_atTop 1] with n hn hK' hP' hM' hn1
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hconv : ∀ y : Plane, ∀ c' : ℝ, c' < rescaledHeight φ n (Y n) y →
      c' * Real.sqrt n < heightReal φ (Y n) y := by
    intro y c' h
    rwa [rescaledHeight_eq_div_sqrt, lt_div_iff₀ hsqn] at h
  have hPq := hconv yP _ hP'
  have hMq := hconv yM _ hM'
  have hsI : (t - (C₁ + 1) * e ^ 2) * Real.sqrt n ≤
      sInf (heightReal φ (Y n) '' (q +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b)) := by
    apply le_csInf
    · exact ⟨_, q, mem_vadd_frameRect.2 ⟨0, 0, by linarith, le_rfl, by linarith, hbpos.le, by simp⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hconv y _ (hK' y (hboxK hy))).le
  have hgain : (C₁ + 2) * e ^ 2 * Real.sqrt n ≤ c * Real.sqrt (f q * a * b * n) := by
    have hfq' : f x₀ / 2 ≤ f q := by have := abs_lt.1 hfq; linarith
    have hfq0 : 0 ≤ f q := by linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hab : e ^ 3 / 4 ≤ a * b := by
      calc e ^ 3 / 4 = e ^ 2 / 2 * (e / 2) := by ring
        _ ≤ a * b := mul_le_mul ha₀.le hb₀.le (by positivity) hapos.le
    have key : ((C₁ + 2) * e ^ 2 * Real.sqrt n) ^ 2 ≤ c ^ 2 * (f q * a * b * n) := by
      calc ((C₁ + 2) * e ^ 2 * Real.sqrt n) ^ 2 = (C₁ + 2) ^ 2 * e * (e ^ 3 * n) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hn0]
            ring
        _ ≤ c ^ 2 * f x₀ / 8 * (e ^ 3 * n) := mul_le_mul_of_nonneg_right hgainc (by positivity)
        _ ≤ c ^ 2 * f q / 4 * (e ^ 3 * n) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := mul_le_mul_of_nonneg_left hfq' (sq_nonneg c)
            linarith
        _ = c ^ 2 * f q * n * (e ^ 3 / 4) := by ring
        _ ≤ c ^ 2 * f q * n * (a * b) :=
            mul_le_mul_of_nonneg_left hab (mul_nonneg (mul_nonneg (sq_nonneg c) hfq0) hn0)
        _ = c ^ 2 * (f q * a * b * n) := by ring
    have hX : 0 ≤ (C₁ + 2) * e ^ 2 * Real.sqrt n := by positivity
    calc (C₁ + 2) * e ^ 2 * Real.sqrt n = Real.sqrt (((C₁ + 2) * e ^ 2 * Real.sqrt n) ^ 2) :=
          (Real.sqrt_sq hX).symm
      _ ≤ Real.sqrt (c ^ 2 * (f q * a * b * n)) := Real.sqrt_le_sqrt key
      _ = c * Real.sqrt (f q * a * b * n) := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hfin : (t + e ^ 2) * Real.sqrt n ≤
      min (min (heightReal φ (Y n) yP) (heightReal φ (Y n) yM))
        (sInf (heightReal φ (Y n) '' (q +ᵥ frameRect e₁ e₂ (-a) 0 (-b) b)) +
          c * Real.sqrt (f q * a * b * n)) := by
    refine le_min (le_min hPq.le hMq.le) ?_
    have : (t + e ^ 2) * Real.sqrt n =
        (t - (C₁ + 1) * e ^ 2) * Real.sqrt n + (C₁ + 2) * e ^ 2 * Real.sqrt n := by ring
    rw [this]
    exact add_le_add hsI hgain
  exact hfin.trans hn

/-- **From rational centres to a ball**: if
`u_n(q) ≥ w √n` eventually at every rational `q = x₀ + α e₁ + β e₂` with `|α| ≤ 5ε²/8`, `|β| ≤ ε/2 + ε²/8`, then,
with four such points within `ε²/8` (in frame coordinates) of `x₀ + (±ε²/2) e₁ + (±ε/2) e₂`, the cone monotonicity
of the frame gives `ū_n ≥ w` on a ball `B(x₀, δ)` for all large `n`. -/
lemma ball_bound {φ : PlanarNorm} {e₁ e₂ : Plane} (hframe : IsMonotoneFrame φ e₁ e₂) (he : cross e₁ e₂ ≠ 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) {Y : ℕ → Set Plane} (hY : ∀ n, (Y n).Finite) {x₀ : Plane} {e w : ℝ}
    (hepos : 0 < e) (he1 : e ≤ 1)
    (hgrow : ∀ (q : Plane) (α β : ℝ), q ∈ rationalPoints → q = x₀ + (α • e₁ + β • e₂) →
      |α| ≤ 5 * e ^ 2 / 8 → |β| ≤ e / 2 + e ^ 2 / 8 →
      ∀ᶠ n : ℕ in atTop, w * Real.sqrt n ≤ heightReal φ (Y n) q) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x₀‖ < δ → w ≤ rescaledHeight φ n (Y n) z := by
  have hesq : e ^ 2 ≤ e := by rw [sq]; exact mul_le_of_le_one_left hepos.le he1
  set η := e ^ 2 / 8 with hη
  have hηpos : 0 < η := by positivity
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
  have g₁ := hgrow q₁ α₁ β₁ hq₁ hq₁e (hb1 _ _ hA1 hα₁) (hb2 _ _ hB1 hβ₁)
  have g₂ := hgrow q₂ α₂ β₂ hq₂ hq₂e (hb1 _ _ hA1 hα₂) (hb2 _ _ hB2 hβ₂)
  have g₃ := hgrow q₃ α₃ β₃ hq₃ hq₃e (hb1 _ _ hA2 hα₃) (hb2 _ _ hB1 hβ₃)
  have g₄ := hgrow q₄ α₄ β₄ hq₄ hq₄e (hb1 _ _ hA2 hα₄) (hb2 _ _ hB2 hβ₄)
  have hα₁' := abs_lt.1 hα₁
  have hα₂' := abs_lt.1 hα₂
  have hα₃' := abs_lt.1 hα₃
  have hα₄' := abs_lt.1 hα₄
  have hβ₁' := abs_lt.1 hβ₁
  have hβ₂' := abs_lt.1 hβ₂
  have hβ₃' := abs_lt.1 hβ₃
  have hβ₄' := abs_lt.1 hβ₄
  set Cr := |cross e₁ e₂|
  have hCrpos : 0 < Cr := abs_pos.2 he
  have hCr0 : Cr ≠ 0 := hCrpos.ne'
  refine ⟨Cr * η / 2, by positivity, ?_⟩
  filter_upwards [g₁, g₂, g₃, g₄, eventually_ge_atTop 1] with n h1 h2 h3 h4 hn1
  intro z hz
  obtain ⟨α', β', hz', hα', hβ'⟩ := frame_coords_bound he he₁ he₂ (z - x₀)
  have hlt : 2 / Cr * ‖z - x₀‖ < η := by
    calc 2 / Cr * ‖z - x₀‖ < 2 / Cr * (Cr * η / 2) := by gcongr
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
  have hzh := hframe (Y n) (hY n) z q₁ q₂ q₃ q₄
    (hQ q₁ α₁ β₁ 1 1 hq₁e (by linarith) (by linarith))
    (hQ q₂ α₂ β₂ 1 (-1) hq₂e (by linarith) (by linarith))
    (hQ q₃ α₃ β₃ (-1) 1 hq₃e (by linarith) (by linarith))
    (hQ q₄ α₄ β₄ (-1) (-1) hq₄e (by linarith) (by linarith)) _ h1 h2 h3 h4
  rw [rescaledHeight_eq_div_sqrt, le_div_iff₀ hsqn]
  exact hzh

/-- **The core of the proof of Lemma 7.1** (with the repair),
in a monotone frame `(e₁, e₂)` of unit vectors with `⟨Dψ(x₀), e₂⟩ = 0 < ⟨Dψ(x₀), e₁⟩`, for one
realization `Y` of the point sets on which Lemma 7.5 holds in that frame: no smooth `ψ` touches `u_*` from below at
`x₀ ∈ U`. -/
theorem lemma71_core {φ : PlanarNorm} {e₁ e₂ : Plane} (hframe : IsMonotoneFrame φ e₁ e₂) (he : cross e₁ e₂ ≠ 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) {c : ℝ} (hc : 0 < c) {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hf : IsAdmissibleDensity U f) {Y : ℕ → Set Plane} (hY : ∀ n, (Y n).Finite)
    (hG : FrameGrowthAt φ U f Y e₁ e₂ c) {x₀ : Plane} (hx₀ : x₀ ∈ U) {ψ : Plane → ℝ}
    (hψ : IsSmoothTestFunctionAt ψ x₀)
    (htouch : TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (Y n)) x₀)
    (h₂ : ⟪gradient ψ x₀, e₂⟫_ℝ = 0) (h₁ : 0 < ⟪gradient ψ x₀, e₁⟫_ℝ) : False := by
  set u : ℕ → Plane → ℝ := fun n => rescaledHeight φ n (Y n) with hu
  obtain ⟨r₀, hr₀, hle, heq⟩ := htouch
  obtain ⟨M, hMpos, r₁, hr₁, htay⟩ := lemma72TaylorStep ψ x₀ hψ
  have hM : 0 ≤ M := hMpos.le
  set κ := ⟪gradient ψ x₀, e₁⟫_ℝ with hκ
  set t := ψ x₀
  have hκpos : 0 < κ := h₁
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
    have h1 := (abs_le.1 (htay (α • e₁ + β • e₂) ((hnorm α β).trans hab))).1
    rw [hinner] at h1
    have h2 : ‖α • e₁ + β • e₂‖ ^ 2 ≤ (|α| + |β|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm α β) 2
    have h3 := mul_le_mul_of_nonneg_left h2 hM
    linarith
  have hstar : ∀ α β : ℝ, |α| + |β| ≤ r₀ →
      (ψ (x₀ + (α • e₁ + β • e₂)) : EReal) ≤ lowerHalfRelaxedLimit u (x₀ + (α • e₁ + β • e₂)) := by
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
  set C₁ := 2 * κ + 16 * M with hC₁
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  set L := (25 * M + 2) / κ + 1 with hL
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
  have hβpos : 0 < c ^ 2 * f x₀ / (8 * (C₁ + 2) ^ 2) := by positivity
  -- the choice of `ε`
  set εmax := min (min (min 1 (1 / L)) (min (r₀ / 5) (r₁ / 5))) (min (r₂ / 5) (c ^ 2 * f x₀ / (8 * (C₁ + 2) ^ 2)))
    with hεmaxdef
  have hεmax : 0 < εmax := by
    rw [hεmaxdef]
    exact lt_min (lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) hβpos)
  obtain ⟨e, hepos, hεlt⟩ : ∃ e : ℝ, 0 < e ∧ e < εmax := ⟨εmax / 2, half_pos hεmax, half_lt_self hεmax⟩
  have hε1 : e ≤ 1 := hεlt.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεL : e ≤ 1 / L := hεlt.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεr₀ : e ≤ r₀ / 5 :=
    hεlt.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεr₁ : e ≤ r₁ / 5 :=
    hεlt.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεr₂ : e ≤ r₂ / 5 := hεlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεγ : e ≤ c ^ 2 * f x₀ / (8 * (C₁ + 2) ^ 2) :=
    hεlt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgainc : (C₁ + 2) ^ 2 * e ≤ c ^ 2 * f x₀ / 8 := by
    rw [le_div_iff₀ (by positivity)] at hεγ
    linarith
  have hLe : L * e ≤ 1 := by
    rw [le_div_iff₀ hLpos] at hεL
    linarith
  have he2pos : 0 < e ^ 2 := pow_pos hepos 2
  have hLe2 : L * e ^ 2 ≤ e := by
    calc L * e ^ 2 = (L * e) * e := by ring
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right hLe hepos.le
      _ = e := one_mul e
  have hLe20 : 0 ≤ L * e ^ 2 := by positivity
  have hLe2' : e ^ 2 ≤ L * e ^ 2 := le_mul_of_one_le_left (sq_nonneg e) hL1
  -- the points `y^±` (repaired: shifted by `L ε²` along `e₁`)
  set yP := x₀ + ((L * e ^ 2) • e₁ + (4 * e) • e₂) with hyP
  set yM := x₀ + ((L * e ^ 2) • e₁ + (-(4 * e)) • e₂) with hyM
  have hpsiY : ∀ β : ℝ, |β| = 4 * e → t + 2 * e ^ 2 ≤ ψ (x₀ + ((L * e ^ 2) • e₁ + β • e₂)) := by
    intro β hβ
    have hs : |L * e ^ 2| + |β| ≤ 5 * e := by rw [abs_of_nonneg hLe20, hβ]; linarith
    have h1 := hpsi (L * e ^ 2) β (hs.trans (by linarith))
    have hsq : (|L * e ^ 2| + |β|) ^ 2 ≤ (5 * e) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    have h2 := mul_le_mul_of_nonneg_left hsq hM
    have h3 := mul_le_mul_of_nonneg_right hκL (sq_nonneg e)
    linarith
  have hYP : ∀ᶠ n : ℕ in atTop, t + e ^ 2 < u n yP := by
    apply eventually_lt_of_lt_lowerHalfRelaxedLimit
    have h1 := hpsiY (4 * e) (abs_of_pos (by positivity))
    have h2 := hstar (L * e ^ 2) (4 * e) (by rw [abs_of_nonneg hLe20, abs_of_pos (by positivity)]; linarith)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) h2
  have hYM : ∀ᶠ n : ℕ in atTop, t + e ^ 2 < u n yM := by
    apply eventually_lt_of_lt_lowerHalfRelaxedLimit
    have h4 : |(-(4 * e))| = 4 * e := by rw [abs_neg, abs_of_pos (by positivity)]
    have h1 := hpsiY (-(4 * e)) h4
    have h2 := hstar (L * e ^ 2) (-(4 * e)) (by rw [abs_of_nonneg hLe20, h4]; linarith)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) h2
  -- the parallelogram `K` and the uniform lower bound on it
  set K := x₀ +ᵥ frameRect e₁ e₂ (-(2 * e ^ 2)) (2 * e ^ 2) (-(2 * e)) (2 * e)
  have hKc : IsCompact K := isCompact_vadd_frameRect _ _ _ _ _ _ _
  have hKpt : ∀ y ∈ K, ∃ α β : ℝ, |α| ≤ 2 * e ^ 2 ∧ |β| ≤ 2 * e ∧ y = x₀ + (α • e₁ + β • e₂) := by
    intro y hy
    obtain ⟨α, β, h1, h2, h3, h4, rfl⟩ := mem_vadd_frameRect.1 hy
    exact ⟨α, β, abs_le.2 ⟨h1, h2⟩, abs_le.2 ⟨h3, h4⟩, rfl⟩
  have hKnorm : ∀ y ∈ K, ‖y - x₀‖ ≤ 4 * e := by
    intro y hy
    obtain ⟨α, β, hα, hβ, rfl⟩ := hKpt y hy
    rw [add_sub_cancel_left]
    have := hnorm α β
    linarith
  have hKstar : ∀ y ∈ K, ((t - (C₁ + 1) * e ^ 2 : ℝ) : EReal) < lowerHalfRelaxedLimit u y := by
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
  have hKev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ K, t - (C₁ + 1) * e ^ 2 < u n y :=
    eventually_forall_lt_of_lt_lowerHalfRelaxedLimit hKc hKstar
  have hKf : ∀ y ∈ K, y ∈ U ∧ |f y - f x₀| < f x₀ / 4 := fun y hy => hr₂U y (by linarith [hKnorm y hy])
  obtain ⟨δ, hδpos, hfinal⟩ := ball_bound hframe he he₁ he₂ hY hepos hε1
    (fun q α β hq hqe hα hβ => growth_near hc hG hepos hε1 hC₁0 hfx₀ hgainc hLe2' hKf hKev hYP hYM hq hqe hα hβ)
  have hlim := le_lowerHalfRelaxedLimit_of_eventually (u := u) hδpos hfinal
  rw [← heq] at hlim
  have := EReal.coe_le_coe_iff.1 hlim
  linarith

/-! ## Lemma 7.1 from its steps -/

/-- **Lemma 7.1 from its steps**: Lemma 7.5 in a
frame (`Lemma71FrameGrowthStep`) and Lemma 6.2 in height-value form (`Lemma74ConeMonotoneStep`). The event of
probability one is the intersection, over the countably many `p ∈ 𝒩*` and the four frames `(w_p, v_p)`,
`(-w_p, -v_p)`, `(v_p, w_p)`, `(-v_p, -w_p)`, of the events of Lemma 7.5 in these frames, and of the a.s. finiteness
of every `X_{nf}`. If the product `⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0` vanished, one factor would vanish and the other
would not (`Dψ(x₀) ≠ 0` and `{w_p, v_p}` is a basis), and `lemma71_core` in the corresponding frame gives a
contradiction. -/
theorem lemma71_of_steps (hgrowth : Lemma71FrameGrowthStep.{u}) (hmono : Lemma74ConeMonotoneStep) :
    Lemma71DualOneStmt.{u} := by
  intro φ U f _hφ hU hUb hf Ω _ P _ X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  have hframes : ∀ p ∈ φ.cornerSet, ∀ᵐ ω ∂P,
      (∃ c > 0, FrameGrowthAt φ U f (fun n => X n ω) (φ.flatW p) (φ.flatV p) c) ∧
      (∃ c > 0, FrameGrowthAt φ U f (fun n => X n ω) (-φ.flatW p) (-φ.flatV p) c) ∧
      (∃ c > 0, FrameGrowthAt φ U f (fun n => X n ω) (φ.flatV p) (φ.flatW p) c) ∧
      (∃ c > 0, FrameGrowthAt φ U f (fun n => X n ω) (-φ.flatV p) (-φ.flatW p) c) := by
    intro p hp
    obtain ⟨-, -, hcross, hfacet⟩ := φ.isFlatConeBasis_flatW_flatV hp
    have hnp : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.2 hp
    have hfacetN : φ.facetCone (-p) = -φ.facetCone p := PlanarNorm.facetCone_neg (φ := φ) p
    have hc0 : cross (φ.flatW p) (φ.flatV p) ≠ 0 := hcross.ne'
    obtain ⟨c₁, hc₁, h₁⟩ := hgrowth φ p (φ.flatW p) (φ.flatV p) hp hc0 hfacet
    obtain ⟨c₂, hc₂, h₂⟩ := hgrowth φ (-p) (-φ.flatW p) (-φ.flatV p) hnp (by rw [cross_neg_neg]; exact hc0) (by
      rw [hfacetN, hfacet]
      ext x
      simp only [Set.mem_neg, Set.mem_setOf_eq]
      constructor
      · rintro ⟨c, d, hc, hd, h⟩
        exact ⟨c, d, hc, hd, by rw [smul_neg, smul_neg, ← neg_neg x, h]; abel⟩
      · rintro ⟨c, d, hc, hd, rfl⟩
        exact ⟨c, d, hc, hd, by rw [smul_neg, smul_neg]; abel⟩)
    obtain ⟨c₃, hc₃, h₃⟩ := hgrowth φ (-p) (φ.flatV p) (φ.flatW p) hnp
      (by rw [cross_swap]; exact neg_ne_zero.2 hc0) (by
      rw [hfacetN, hfacet]
      ext x
      simp only [Set.mem_neg, Set.mem_setOf_eq]
      constructor
      · rintro ⟨c, d, hc, hd, h⟩
        exact ⟨d, c, hd, hc, by rw [← neg_neg x, h]; abel⟩
      · rintro ⟨c, d, hc, hd, rfl⟩
        exact ⟨d, c, hd, hc, by abel⟩)
    obtain ⟨c₄, hc₄, h₄⟩ := hgrowth φ p (-φ.flatV p) (-φ.flatW p) hp
      (by rw [cross_neg_neg, cross_swap]; exact neg_ne_zero.2 hc0) (by
      rw [hfacet]
      ext x
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨c, d, hc, hd, rfl⟩
        exact ⟨d, c, hd, hc, by rw [smul_neg, smul_neg]; abel⟩
      · rintro ⟨c, d, hc, hd, rfl⟩
        exact ⟨d, c, hd, hc, by rw [smul_neg, smul_neg]; abel⟩)
    filter_upwards [h₁ U f hU hUb hf Ω P X hX, h₂ U f hU hUb hf Ω P X hX, h₃ U f hU hUb hf Ω P X hX,
      h₄ U f hU hUb hf Ω P X hX] with ω g₁ g₂ g₃ g₄
    exact ⟨⟨c₁, hc₁, g₁⟩, ⟨c₂, hc₂, g₂⟩, ⟨c₃, hc₃, g₃⟩, ⟨c₄, hc₄, g₄⟩⟩
  filter_upwards [hfin, (ae_ball_iff (PlanarNorm.countable_cornerSet (φ := φ))).2 hframes] with ω hfinω hω
  intro x₀ hx₀ p hp ψ hψ htouch hg hprod
  obtain ⟨⟨c₁, hc₁, g₁⟩, ⟨c₂, hc₂, g₂⟩, ⟨c₃, hc₃, g₃⟩, ⟨c₄, hc₄, g₄⟩⟩ := hω p hp
  obtain ⟨hw1, hv1, hcross, -⟩ := φ.isFlatConeBasis_flatW_flatV hp
  have hMf := isMonotoneFrame_flat hmono hp
  have hc0 : cross (φ.flatW p) (φ.flatV p) ≠ 0 := hcross.ne'
  have hw1' : ‖-φ.flatW p‖ = 1 := by rw [norm_neg, hw1]
  have hv1' : ‖-φ.flatV p‖ = 1 := by rw [norm_neg, hv1]
  by_contra hlt
  have h0 : ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ = 0 :=
    le_antisymm (not_lt.1 hlt) hprod
  rcases mul_eq_zero.1 h0 with hv0 | hw0
  · have hw0 : ⟪gradient ψ x₀, φ.flatW p⟫_ℝ ≠ 0 := fun h => hg (eq_zero_of_inner_eq_zero hc0 h hv0)
    rcases lt_or_gt_of_ne hw0 with hneg | hpos
    · exact lemma71_core hMf.neg (by rw [cross_neg_neg]; exact hc0) hw1' hv1' hc₂ hU hf hfinω g₂ hx₀ hψ htouch
        (by rw [inner_neg_right, hv0, neg_zero]) (by rw [inner_neg_right]; linarith)
    · exact lemma71_core hMf hc0 hw1 hv1 hc₁ hU hf hfinω g₁ hx₀ hψ htouch hv0 hpos
  · have hv0 : ⟪gradient ψ x₀, φ.flatV p⟫_ℝ ≠ 0 := fun h => hg (eq_zero_of_inner_eq_zero hc0 hw0 h)
    rcases lt_or_gt_of_ne hv0 with hneg | hpos
    · exact lemma71_core hMf.swap.neg (by rw [cross_neg_neg, cross_swap]; exact neg_ne_zero.2 hc0) hv1' hw1'
        hc₄ hU hf hfinω g₄ hx₀ hψ htouch (by rw [inner_neg_right, hw0, neg_zero])
        (by rw [inner_neg_right]; linarith)
    · exact lemma71_core hMf.swap (by rw [cross_swap]; exact neg_ne_zero.2 hc0) hv1 hw1 hc₃ hU hf hfinω g₃
        hx₀ hψ htouch hw0 hpos

/-! ## Lemma 7.5 in a frame, from the printed Lemma 7.5 -/

/-- Pareto hulls only depend on the norm up to a positive factor. -/
lemma paretoHull_eq_of_eq_mul {φ₁ φ₂ : PlanarNorm} {c : ℝ} (hc : 0 < c) (h : ∀ z, φ₁ z = c * φ₂ z)
    (A : Set Plane) : paretoHull φ₁ A = paretoHull φ₂ A := by
  ext x
  simp only [paretoHull, Set.mem_setOf_eq, h]
  constructor
  · intro hx y hy
    obtain ⟨a, ha, hlt⟩ := hx y hy
    exact ⟨a, ha, lt_of_mul_lt_mul_left hlt hc.le⟩
  · intro hx y hy
    obtain ⟨a, ha, hlt⟩ := hx y hy
    exact ⟨a, ha, mul_lt_mul_of_pos_left hlt hc⟩

/-- Pareto hull peeling only depends on the norm up to a positive factor. -/
lemma peel_eq_of_eq_mul {φ₁ φ₂ : PlanarNorm} {c : ℝ} (hc : 0 < c) (h : ∀ z, φ₁ z = c * φ₂ z)
    (A : Set Plane) : ∀ k, peel φ₁ A k = peel φ₂ A k
  | 0 => rfl
  | k + 1 => by
    show paretoHull φ₁ (A ∩ interior (peel φ₁ A k)) = paretoHull φ₂ (A ∩ interior (peel φ₂ A k))
    rw [peel_eq_of_eq_mul hc h A k, paretoHull_eq_of_eq_mul hc h]

/-- The height function (eq. `eq:height`) only depends on the norm up to a positive factor. -/
lemma height_eq_of_eq_mul {φ₁ φ₂ : PlanarNorm} {c : ℝ} (hc : 0 < c) (h : ∀ z, φ₁ z = c * φ₂ z)
    (A : Set Plane) (x : Plane) : height φ₁ A x = height φ₂ A x := by
  simp only [height, peel_eq_of_eq_mul hc h A]

/-- **Normal form of a frame** ("by an affine transformation, using Corollary 2.3, we may assume
`Q_p = [0, ∞)²`"): if `𝒬_{p₀} = {c e₂ - d e₁ | c, d ≥ 0}` for `p₀ ∈ 𝒩*`, then with `L(z) = z₁ e₁ + z₂ e₂`
(`qLinearEquiv`, eq. `eq:q-linear-map`) and `p' = (⟨p₀, e₁⟩, ⟨p₀, e₂⟩)`, `p'` is a corner of `φ ∘ L` with
`Q_{p'} = [0, ∞)²` and `𝒬_{p'} = (-∞, 0] × [0, ∞)`. -/
theorem normalForm_of_frame {φ : PlanarNorm} {p₀ e₁ e₂ : Plane} (hp₀ : p₀ ∈ φ.cornerSet) (he : cross e₁ e₂ ≠ 0)
    (hfacet : φ.facetCone p₀ = {x | ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ x = c • e₂ - d • e₁}) :
    pt ⟪p₀, e₁⟫_ℝ ⟪p₀, e₂⟫_ℝ ∈ (φ.compLinearEquiv (qLinearEquiv he)).cornerSet ∧
      (φ.compLinearEquiv (qLinearEquiv he)).flatCone (pt ⟪p₀, e₁⟫_ℝ ⟪p₀, e₂⟫_ℝ) = upperRightQuadrant ∧
      (φ.compLinearEquiv (qLinearEquiv he)).facetCone (pt ⟪p₀, e₁⟫_ℝ ⟪p₀, e₂⟫_ℝ) =
        {z | z 0 ≤ 0 ∧ 0 ≤ z 1} := by
  set e : Plane ≃ₗ[ℝ] Plane := qLinearEquiv he with hedef
  have hp' : ∀ y, ⟪pt ⟪p₀, e₁⟫_ℝ ⟪p₀, e₂⟫_ℝ, y⟫_ℝ = ⟪p₀, e y⟫_ℝ := fun y => by
    rw [inner_eq_coord (pt _ _) y, hedef, qLinearEquiv_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, pt_zero, pt_one]
    ring
  have hp'' := φ.mem_cornerSet_compLinearEquiv e hp' hp₀
  have he10 : e (pt 1 0) = e₁ := by
    rw [hedef, qLinearEquiv_apply, pt_zero, pt_one, one_smul, zero_smul, add_zero]
  have he01 : e (pt 0 1) = e₂ := by
    rw [hedef, qLinearEquiv_apply, pt_zero, pt_one, one_smul, zero_smul, zero_add]
  have hfacet' : (φ.compLinearEquiv e).facetCone (pt ⟪p₀, e₁⟫_ℝ ⟪p₀, e₂⟫_ℝ) =
      {x | ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ x = c • pt 0 1 - d • pt 1 0} := by
    rw [φ.facetCone_compLinearEquiv e hp', hfacet]
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, d, hc0, hd0, hy⟩
      refine ⟨c, d, hc0, hd0, e.injective ?_⟩
      rw [hy, map_sub, map_smul, map_smul, he10, he01]
    · rintro ⟨c, d, hc0, hd0, rfl⟩
      exact ⟨c, d, hc0, hd0, by rw [map_sub, map_smul, map_smul, he10, he01]⟩
  have hbasis : (φ.compLinearEquiv e).IsFlatConeBasis (pt ⟪p₀, e₁⟫_ℝ ⟪p₀, e₂⟫_ℝ) (pt 1 0) (pt 0 1) :=
    ⟨norm_eq_one_of_coord (by simp), norm_eq_one_of_coord (by simp), by simp [cross], hfacet'⟩
  obtain ⟨hW, hV⟩ := hbasis.unique ((φ.compLinearEquiv e).isFlatConeBasis_flatW_flatV hp'')
  refine ⟨hp'', ?_, ?_⟩
  · ext y
    simp only [PlanarNorm.flatCone, hW, hV, upperRightQuadrant, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, pt_zero, pt_one, smul_eq_mul]
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      refine ⟨y 0, y 1, h0, h1, ?_⟩
      rw [plane_ext_iff]
      simp
  · rw [hfacet']
    ext y
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, d, hc0, hd0, rfl⟩
      simp only [PiLp.sub_apply, PiLp.smul_apply, pt_zero, pt_one, smul_eq_mul]
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      refine ⟨y 1, -(y 0), h1, by linarith, ?_⟩
      rw [plane_ext_iff]
      simp

/-- The image of the intensity `n f(x) 1_U(x) dx` under a homeomorphism `S` with `S_* λ = c λ` is
`n c f(S^{-1} z) 1_{S(U)}(z) dz` (the change of variables implicit in the paper). -/
lemma poissonIntensity_map_homeomorph (S : Plane ≃ₜ Plane) {c : ℝ} (hc : 0 ≤ c)
    (hvol : Measure.map S volume = ENNReal.ofReal c • (volume : Measure Plane)) {U : Set Plane} (hU : IsOpen U)
    (f : Plane → ℝ) (n : ℕ) :
    (poissonIntensity U fun x => (n : ℝ) * f x).map S =
      poissonIntensity (S '' U) fun z => (n : ℝ) * (c * f (S.symm z)) := by
  have hTm : Measurable S := S.continuous.measurable
  let em : Plane ≃ᵐ Plane := S.toMeasurableEquiv
  have hem : ⇑em = ⇑S := rfl
  have hTU : MeasurableSet (S '' U) := (S.isOpenMap U hU).measurableSet
  ext B hB
  rw [Measure.map_apply hTm hB, poissonIntensity_apply _ _ (hTm hB), poissonIntensity_apply _ _ hB,
    inter_comm (S ⁻¹' B) U, inter_comm B (S '' U), ← setLIntegral_indicator hU.measurableSet,
    ← setLIntegral_indicator hTU]
  set F : Plane → ℝ≥0∞ := (S '' U).indicator (fun z => ENNReal.ofReal ((n : ℝ) * f (S.symm z))) with hF
  have hcomp : ∀ x, U.indicator (fun x => ENNReal.ofReal ((n : ℝ) * f x)) x = F (S x) := fun x => by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, hF, indicator_of_mem (mem_image_of_mem S hx), S.symm_apply_apply]
    · rw [indicator_of_notMem hx, hF, indicator_of_notMem fun h => hx (S.injective.mem_set_image.1 h)]
  have hRHS : ∀ z, (S '' U).indicator (fun z => ENNReal.ofReal ((n : ℝ) * (c * f (S.symm z)))) z =
      ENNReal.ofReal c * F z := fun z => by
    by_cases hz : z ∈ S '' U
    · rw [indicator_of_mem hz, hF, indicator_of_mem hz, ← ENNReal.ofReal_mul hc]
      congr 1
      ring
    · rw [indicator_of_notMem hz, hF, indicator_of_notMem hz, mul_zero]
  simp_rw [hcomp, hRHS]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 : ∫⁻ z in B, F z ∂(Measure.map S volume) = ∫⁻ x in S ⁻¹' B, F (S x) := by
    rw [← hem, MeasurableEquiv.restrict_map, lintegral_map_equiv]
  rw [← h1, hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- `{z | z₁ > 0, z₂ > 0} ⊆ int([0, ∞)²)`. -/
lemma mem_interior_upperRightQuadrant {z : Plane} (h0 : 0 < z 0) (h1 : 0 < z 1) :
    z ∈ interior upperRightQuadrant := by
  have hopen : IsOpen {w : Plane | 0 < w 0 ∧ 0 < w 1} :=
    (isOpen_lt continuous_const (continuous_coord 0)).inter (isOpen_lt continuous_const (continuous_coord 1))
  have hsub : {w : Plane | 0 < w 0 ∧ 0 < w 1} ⊆ upperRightQuadrant := fun w hw => ⟨hw.1.le, hw.2.le⟩
  exact interior_maximal hsub hopen ⟨h0, h1⟩

/-- `{z | z₁ < 0 < z₂} ⊆ int((-∞, 0] × [0, ∞))`. -/
lemma mem_interior_upperLeftQuadrant {z : Plane} (h0 : z 0 < 0) (h1 : 0 < z 1) :
    z ∈ interior {w : Plane | w 0 ≤ 0 ∧ 0 ≤ w 1} := by
  have hopen : IsOpen {w : Plane | w 0 < 0 ∧ 0 < w 1} :=
    (isOpen_lt (continuous_coord 0) continuous_const).inter (isOpen_lt continuous_const (continuous_coord 1))
  have hsub : {w : Plane | w 0 < 0 ∧ 0 < w 1} ⊆ {w : Plane | w 0 ≤ 0 ∧ 0 ≤ w 1} :=
    fun w hw => ⟨hw.1.le, hw.2.le⟩
  exact interior_maximal hsub hopen ⟨h0, h1⟩

/-- `ℚ²` is countable. -/
lemma countable_rationalPoints : rationalPoints.Countable := by
  have : rationalPoints = Set.range (fun r : ℚ × ℚ => pt r.1 r.2) := by
    ext x
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨(a, b), rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r.1, r.2, rfl⟩
  rw [this]
  exact Set.countable_range _

/-- **`Lemma71FrameGrowthStep`** from the printed Lemma 7.5: for
each rational centre `q` with `f(q) > 0`, the affine map `S_q(x) = λ_q L^{-1}(x - q)`, `λ_q = (|det L^{-1}|⁻¹ f(q))^{1/2}`,
transports the processes (mapping theorem) to Poisson processes of intensity `n f̃` on `S_q(U)` with
`f̃ = |det(λ_q L^{-1})|⁻¹ f ∘ S_q^{-1}`, `f̃(0) = 1`, and the heights for `φ` to the heights for `φ ∘ L`
(Corollary 2.3 for `λ_q L^{-1}`, invariance under `φ ↦ λ_q⁻¹ φ` and under translations). Lemma 7.5 for `φ ∘ L` at
`p' = (⟨p₀, e₁⟩, ⟨p₀, e₂⟩)` and the centre `0`, with `a', b' ∈ ℚ` and `a = a'/λ_q`, `b = b'/λ_q`, gives the gain
`ρ(1) √(a' b' n) = ρ(1) |det L^{-1}|^{-1/2} √(f(q) a b n)`. This evaluates `ρ` only at `1` (see "A gap in `ρ`"
in the module docstring). -/
theorem lemma71FrameGrowthStep_of_lemma75 (h75 : Lemma75UnidirectionalGrowthStmt.{u}) :
    Lemma71FrameGrowthStep.{u} := by
  intro φ p₀ e₁ e₂ hp₀ he hfacet
  obtain ⟨hp', hQ', hF'⟩ := normalForm_of_frame hp₀ he hfacet
  set e : Plane ≃ₗ[ℝ] Plane := qLinearEquiv he with hedef
  set φ' := φ.compLinearEquiv e
  set p' := pt ⟪p₀, e₁⟫_ℝ ⟪p₀, e₂⟫_ℝ
  obtain ⟨ρ, hρ, h75'⟩ := h75 φ' p' hp' hQ'
  have hdetT : LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane) ≠ 0 := e.symm.isUnit_det'.ne_zero
  set κT := |(LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane))⁻¹| with hκT
  have hκTpos : 0 < κT := abs_pos.2 (inv_ne_zero hdetT)
  refine ⟨ρ 1 * Real.sqrt κT, mul_pos (hρ 1 one_pos) (Real.sqrt_pos.2 hκTpos), ?_⟩
  intro U f hU hUb hf Ω _ P _ X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  unfold FrameGrowthAt
  refine (ae_ball_iff countable_rationalPoints).2 fun q _ => ?_
  by_cases hfq : 0 < f q
  swap
  · refine Filter.Eventually.of_forall fun ω => ?_
    intro a₀ a₁ b₀ b₁ ha₀ ha₀₁ hb₀ hb₀₁
    refine ⟨(a₀ + a₁) / 2, (b₀ + b₁) / 2, by linarith, by linarith, by linarith, by linarith, fun hbox => ?_⟩
    exfalso
    have hqbox : q ∈ q +ᵥ frameRect e₁ e₂ (-((a₀ + a₁) / 2)) 0 (-((b₀ + b₁) / 2)) ((b₀ + b₁) / 2) :=
      mem_vadd_frameRect.2 ⟨0, 0, by linarith, le_rfl, by linarith, by linarith, by simp⟩
    exact hfq (hf.2.1 q (hbox hqbox).1)
  -- the rescaling `λ_q` and the linear part `L_q = λ_q L^{-1}`
  set lam := Real.sqrt (κT * f q)
  have hlam : 0 < lam := Real.sqrt_pos.2 (mul_pos hκTpos hfq)
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hlam2 : lam ^ 2 = κT * f q := Real.sq_sqrt (mul_pos hκTpos hfq).le
  have hcancel : ∀ x : ℝ, lam * (x / lam) = x := fun x => by rw [mul_comm, div_mul_cancel₀ x hlam0]
  set Lq : Plane ≃ₗ[ℝ] Plane := e.symm.trans (LinearEquiv.smulOfNeZero ℝ Plane lam hlam0)
  have hLq : ∀ x, Lq x = lam • e.symm x := fun x => rfl
  have hLqsymm : ∀ z, Lq.symm z = lam⁻¹ • e z := fun z => by
    apply Lq.injective
    rw [LinearEquiv.apply_symm_apply, hLq, map_smul, LinearEquiv.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ hlam0, one_smul]
  have hLlin : (Lq : Plane →ₗ[ℝ] Plane) = lam • (e.symm : Plane →ₗ[ℝ] Plane) :=
    LinearMap.ext fun x => hLq x
  have hdetL : LinearMap.det (Lq : Plane →ₗ[ℝ] Plane) =
      lam ^ 2 * LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane) := by
    rw [hLlin, LinearMap.det_smul, finrank_euclideanSpace_fin]
  have hdetL0 : LinearMap.det (Lq : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    rw [hdetL]
    exact mul_ne_zero (pow_ne_zero 2 hlam0) hdetT
  set cq := |(LinearMap.det (Lq : Plane →ₗ[ℝ] Plane))⁻¹| with hcqdef
  have hcqpos : 0 < cq := abs_pos.2 (inv_ne_zero hdetL0)
  have hcq : cq * f q = 1 := by
    rw [hcqdef, hdetL, mul_inv, abs_mul, ← hκT, abs_of_pos (inv_pos.2 (pow_pos hlam 2)), hlam2]
    have h1 : κT * f q ≠ 0 := (mul_pos hκTpos hfq).ne'
    calc (κT * f q)⁻¹ * κT * f q = (κT * f q)⁻¹ * (κT * f q) := by ring
      _ = 1 := inv_mul_cancel₀ h1
  -- the affine map `S_q(x) = L_q x - L_q q`
  set v : Plane := -(Lq q) with hvdef
  set S : Plane ≃ₜ Plane := (Lq.toContinuousLinearEquiv.toHomeomorph).trans (Homeomorph.addLeft v)
  have hSx : ∀ x, S x = v + Lq x := fun x => rfl
  have hSframe : ∀ α β : ℝ, S (q + (α • e₁ + β • e₂)) = pt (lam * α) (lam * β) := by
    intro α β
    have h1 : e.symm (α • e₁ + β • e₂) = pt α β := by
      rw [LinearEquiv.symm_apply_eq, hedef, qLinearEquiv_apply, pt_zero, pt_one]
    rw [hSx, hvdef, map_add, hLq (α • e₁ + β • e₂), h1, neg_add_cancel_left, plane_ext_iff]
    simp
  have hSsymm : ∀ z, S.symm z = q + ((z 0 / lam) • e₁ + (z 1 / lam) • e₂) := by
    intro z
    rw [Homeomorph.symm_apply_eq, hSframe, hcancel, hcancel]
    exact plane_ext_iff.2 ⟨rfl, rfl⟩
  have hS0 : S q = 0 := by rw [hSx, hvdef, neg_add_cancel]
  have hS0symm : S.symm 0 = q := by rw [Homeomorph.symm_apply_eq, hS0]
  have hvolL : Measure.map Lq volume = ENNReal.ofReal cq • (volume : Measure Plane) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdetL0
  have hvolS : Measure.map S volume = ENNReal.ofReal cq • (volume : Measure Plane) := by
    have hS : (S : Plane → Plane) = (fun y => v + y) ∘ Lq := rfl
    rw [hS, ← Measure.map_map (measurable_const_add v)
      (show Measurable (Lq : Plane → Plane) from Lq.toContinuousLinearEquiv.continuous.measurable), hvolL,
      Measure.map_smul, map_add_left_eq_self]
  -- the transported processes and density
  have hXS : ∀ n : ℕ, IsPoissonPointProcess P (fun ω => S '' X n ω)
      (poissonIntensity (S '' U) fun z => (n : ℝ) * (cq * f (S.symm z))) := fun n => by
    rw [← poissonIntensity_map_homeomorph S hcqpos.le hvolS hU f n]
    exact (hX n).image S.continuous.measurable S.injective
  have hSU : IsOpen (S '' U) := S.isOpenMap U hU
  have hSUb : Bornology.IsBounded (S '' U) :=
    ((hUb.isCompact_closure.image S.continuous).isBounded).subset (Set.image_mono subset_closure)
  have hmem : ∀ z ∈ S '' U, S.symm z ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hf' : IsAdmissibleDensity (S '' U) fun z => cq * f (S.symm z) := by
    obtain ⟨⟨C, hC⟩, hpos, hcont⟩ := hf
    refine ⟨⟨cq * C, fun z hz => mul_le_mul_of_nonneg_left (hC _ (hmem z hz)) hcqpos.le⟩,
      fun z hz => mul_pos hcqpos (hpos _ (hmem z hz)), ?_⟩
    exact continuousOn_const.mul (hcont.comp S.symm.continuous.continuousOn hmem)
  have hzero : (0 : Plane) ∈ rationalPoints := ⟨0, 0, by rw [plane_ext_iff]; simp⟩
  filter_upwards [hfin, h75' (S '' U) (fun z => cq * f (S.symm z)) hSU hSUb hf' Ω P
    (fun n ω => S '' X n ω) hXS] with ω hfinω hω
  -- the heights are transported
  have hheight : ∀ (n : ℕ) (y : Plane), heightReal φ' (S '' X n ω) (S y) = heightReal φ (X n ω) y := by
    intro n y
    have hnorm : ∀ z, (φ.compLinearEquiv Lq.symm) z = lam⁻¹ * φ' z := fun z => by
      show φ (Lq.symm z) = lam⁻¹ * φ (e z)
      rw [hLqsymm, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlam)]
    have himg : S '' X n ω = v +ᵥ Lq '' X n ω := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Set.mem_vadd_set.2 ⟨Lq x, ⟨x, hx, rfl⟩, rfl⟩
      · intro hz
        obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_vadd_set.1 hz
        exact ⟨x, hx, rfl⟩
    unfold heightReal
    rw [himg, hSx, height_vadd, ← height_eq_of_eq_mul (inv_pos.2 hlam) hnorm,
      ← cor23 φ (X n ω) (hfinω n) Lq y]
  intro a₀ a₁ b₀ b₁ ha₀ ha₀₁ hb₀ hb₀₁
  obtain ⟨a', ha'₀, ha'₁⟩ := exists_rat_btwn (mul_lt_mul_of_pos_left ha₀₁ hlam)
  obtain ⟨b', hb'₀, hb'₁⟩ := exists_rat_btwn (mul_lt_mul_of_pos_left hb₀₁ hlam)
  have ha'pos : (0 : ℝ) < a' := lt_trans (mul_pos hlam ha₀) ha'₀
  have hb'pos : (0 : ℝ) < b' := lt_trans (mul_pos hlam hb₀) hb'₀
  refine ⟨a' / lam, b' / lam, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hlam]; linarith
  · rw [div_lt_iff₀ hlam]; linarith
  · rw [lt_div_iff₀ hlam]; linarith
  · rw [div_lt_iff₀ hlam]; linarith
  intro hbox yP yM hyP hyM
  -- the box
  have hboxeq : (0 : Plane) +ᵥ rect (pt (-(a' : ℝ)) (-(b' : ℝ))) (pt 0 (b' : ℝ)) =
      S '' (q +ᵥ frameRect e₁ e₂ (-(a' / lam)) 0 (-(b' / lam)) (b' / lam)) := by
    rw [zero_vadd]
    ext z
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨S.symm z, ?_, S.apply_symm_apply z⟩
      rw [hSsymm z]
      refine mem_vadd_frameRect.2 ⟨z 0 / lam, z 1 / lam, ?_, ?_, ?_, ?_, rfl⟩
      · rw [le_div_iff₀ hlam, neg_mul, div_mul_cancel₀ _ hlam0]
        exact h1
      · rw [div_le_iff₀ hlam, zero_mul]
        exact h2
      · rw [le_div_iff₀ hlam, neg_mul, div_mul_cancel₀ _ hlam0]
        exact h3
      · rw [div_le_iff₀ hlam, div_mul_cancel₀ _ hlam0]
        exact h4
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨α, β, h1, h2, h3, h4, rfl⟩ := mem_vadd_frameRect.1 hx
      rw [hSframe]
      have k1 := mul_le_mul_of_nonneg_left h1 hlam.le
      have k2 := mul_le_mul_of_nonneg_left h2 hlam.le
      have k3 := mul_le_mul_of_nonneg_left h3 hlam.le
      have k4 := mul_le_mul_of_nonneg_left h4 hlam.le
      rw [mul_neg, hcancel] at k1 k3
      rw [mul_zero] at k2
      rw [hcancel] at k4
      exact ⟨k1, k2, k3, k4⟩
  have hbox' : (0 : Plane) +ᵥ rect (pt (-(a' : ℝ)) (-(b' : ℝ))) (pt 0 (b' : ℝ)) ⊆
      {x | x ∈ S '' U ∧ (fun z => cq * f (S.symm z)) 0 / 2 < (fun z => cq * f (S.symm z)) x} := by
    rw [hboxeq]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxU, hfx⟩ := hbox hx
    refine ⟨⟨x, hxU, rfl⟩, ?_⟩
    show cq * f (S.symm 0) / 2 < cq * f (S.symm (S x))
    rw [hS0symm, S.symm_apply_apply]
    have := mul_lt_mul_of_pos_left hfx hcqpos
    linarith
  -- the two points
  obtain ⟨αP, βP, hαP, hβP, hyPe⟩ := mem_vadd_frameQuadrant.1 hyP
  obtain ⟨αM, βM, hαM, hβM, hyMe⟩ := mem_vadd_frameQuadrant.1 hyM
  have hyP' : S yP ∈ ((0 : Plane) + pt 0 (b' : ℝ)) +ᵥ interior (φ'.flatCone p') := by
    have h1 : yP = q + (αP • e₁ + (b' / lam + βP) • e₂) := by rw [hyPe, add_smul]; abel
    rw [h1, hSframe, mul_add, hcancel, hQ']
    refine Set.mem_vadd_set.2 ⟨pt (lam * αP) (lam * βP),
      mem_interior_upperRightQuadrant (by rw [pt_zero]; exact mul_pos hlam (by linarith))
        (by rw [pt_one]; exact mul_pos hlam (by linarith)), ?_⟩
    rw [vadd_eq_add, zero_add]
    exact plane_ext_iff.2 ⟨by simp, by simp⟩
  have hyM' : S yM ∈ ((0 : Plane) + pt 0 (-(b' : ℝ))) +ᵥ -interior (φ'.facetCone p') := by
    have h1 : yM = q + (αM • e₁ + (βM - b' / lam) • e₂) := by rw [hyMe, sub_smul]; abel
    rw [h1, hSframe, mul_sub, hcancel, hF']
    refine Set.mem_vadd_set.2 ⟨pt (lam * αM) (lam * βM), Set.mem_neg.2 ?_, ?_⟩
    · refine mem_interior_upperLeftQuadrant ?_ ?_
      · rw [PiLp.neg_apply, pt_zero]
        exact neg_neg_of_pos (mul_pos hlam (by linarith))
      · rw [PiLp.neg_apply, pt_one]
        exact neg_pos.2 (mul_neg_of_pos_of_neg hlam (by linarith))
    · rw [vadd_eq_add, zero_add]
      exact plane_ext_iff.2 ⟨by simp, by simp only [PiLp.add_apply, pt_one]; ring⟩
  have hsq : ∀ n : ℕ, ρ 1 * Real.sqrt κT * Real.sqrt (f q * (a' / lam) * (b' / lam) * n) =
      ρ 1 * Real.sqrt (a' * b' * n) := by
    intro n
    rw [mul_assoc, ← Real.sqrt_mul hκTpos.le]
    congr 2
    have : κT * (f q * (a' / lam) * (b' / lam) * n) = (κT * f q) / lam ^ 2 * (a' * b' * n) := by ring
    rw [this, ← hlam2, div_self (pow_ne_zero 2 hlam0), one_mul]
  have hev := hω 0 hzero a' b' (by exact_mod_cast ha'pos) (by exact_mod_cast hb'pos) hbox' (S yP) (S yM)
    hyP' hyM'
  filter_upwards [hev] with n hn
  have hn' : min (min (heightReal φ' (S '' X n ω) (S yP)) (heightReal φ' (S '' X n ω) (S yM)))
      (sInf (heightReal φ' (S '' X n ω) '' ((0 : Plane) +ᵥ rect (pt (-(a' : ℝ)) (-(b' : ℝ))) (pt 0 (b' : ℝ)))) +
        ρ (cq * f (S.symm 0)) * Real.sqrt (a' * b' * n)) ≤ heightReal φ' (S '' X n ω) 0 := hn
  rw [hboxeq, Set.image_image, hS0symm, hcq, ← hS0] at hn'
  simp only [hheight n] at hn'
  rw [hsq n]
  exact hn'

end DualOne

/-- **Lemma 7.1** (`lemma:degenerate-directions-dual-1`), from the
printed Lemma 7.5 (`Lemma75UnidirectionalGrowthStmt`), with Corollary 2.3 (`cor23`), Lemma 6.2 (`lemma62`) and
Theorem 2.1 (`thm21`). -/
theorem lemma71_of_lemma75 (h75 : Lemma75UnidirectionalGrowthStmt.{u}) : Lemma71DualOneStmt.{u} :=
  DualOne.lemma71_of_steps (DualOne.lemma71FrameGrowthStep_of_lemma75 h75)
    (lemma74ConeMonotoneStep_of_lemma62_thm21 (lemma62 thm21) thm21)

end ParetoPeeling
