import ParetoPeeling.Steps.Sec7.Lemma77
import ParetoPeeling.Steps.Sec7.Prop74
import ParetoPeeling.Proofs.Sec7.Nonzero

/-! # Steps of the proof of Lemma 7.6 (reduced planar growth)

Division into steps of the proof of Lemma 7.6 (`lemma:reduced-planar-growth`)
from Lemma 7.7 in its monotone form (`Lemma77MonotoneStmt`), Proposition 7.3
(`Prop73SpecialParetoStmt`, in the base-point form `PlanarNorm.IsSpecialParetoChoice.mem_interior_paretoHull`) and the
dynamic programming principle (Proposition 2.1 with Theorem 2.1, `le_height_of_mem_interior_paretoHull`).

**The choices** (`lemma76_of_steps`). `ζ, R̄` are the functions of Proposition 7.3, `𝒟 ⊆ ℰ̃` is a countable dense
subset (eq. `eq:dense-set-approximation`; `ℝ²` is separable), `ρ₇₇` is the monotone function of Lemma 7.7
for `(ζ, R̄, 𝒟)`, and the function of Lemma 7.6 is `ρ(t) = ρ₇₇(t/2)`.

**The argument.** Let `c ∈ ℝ` be below the left-hand side `min {u_*(x^{-,+}), u_*(x^{+,+}), s + ρ(f(x₀)) √(2ab)}`.
Write `c ≤ r + λ ρ₇₇(f(x₀)/2) √(2ab)` with `r < s` real and `λ ∈ (0, 1)` (`exists_real_lt_and_le_add_mul`), and take
rationals `a' ∈ (λa, a)`, `b' ∈ (λb, b)` (the paper's `a - ν`, `b - ν`). The geometric step (`Lemma76GeometryStep`)
gives rational centres `x^{±,-}` and `q' ∈ 𝒟 ∩ B(q, R̄(q))`. For all large `n`:
* `c √n < u_n(x^{±,+})` (definition of `u_*`) and `r √n < u_n` on `x₀ + D^q_-[a, b]` (compactness,
  `eventually_forall_lt_of_lt_lowerHalfRelaxedLimit`; the step "`liminf n^{-1/2} s_n ≥ s`");
* Lemma 7.7 at the centres `x^{±,-}` gives `u_n(x^{±,-}) ≥ c √n`, since
  `ρ₇₇(f(x^{±,-})) ≥ ρ₇₇(f(x₀)/2)` and `√(2a'b') ≥ λ √(2ab)`;
* Proposition 7.3 and the dynamic programming principle give `u_n(y) ≥ c √n` for every `y` in a fixed
  ball around `x₀` (`le_heightReal_of_specialPareto`).
Hence `u_*(x₀) ≥ c` (`le_lowerHalfRelaxedLimit_of_eventually`), and `c` was arbitrary.

**Deviations from the printed proof.**
* The sequence `x^{(n)} → x₀` with `n^{-1/2} u_n(x^{(n)}) → u_*(x₀)` exists only along a subsequence. It is
  not used: the lower bound is proved for all `y` in a ball around `x₀` and all large `n`, which bounds `u_*(x₀)`
  directly.
* Lemma 7.7 needs `a, b ∈ ℚ`; the sides `a - ν, b - ν` are replaced by rationals `a' < a`, `b' < b`.
* Lemma 7.7 at the centre `x^{±,-}` gives the gain `ρ₇₇(f(x^{±,-}))` and needs
  `x^{±,-} + D^{q'}_-[a', b'] ⊆ {f > f(x^{±,-})/2}`. The gain is bounded below by `ρ₇₇(f(x₀)/2)` because `ρ₇₇` is
  monotone (gap G-ρ, `Lemma77MonotoneStmt`) and `f(x^{±,-}) > f(x₀)/2`; this is why `ρ(t) = ρ₇₇(t/2)`. The inclusion
  uses the continuity of `f`: `min f > f(x₀)/2` on the compact rectangle, and `x^{±,-}` is close to `x₀`.
* `q' ∈ 𝒟` exists by density of `𝒟` in `ℰ̃`; the uniform condition
  `x₀ + D^q_-[a, b] ⊆ x^{±,+} - int(Q_{±,+}(q'))` holds for `q'` near `q` by compactness (tube lemma).
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace Pointwise ENNReal Topology

namespace ParetoPeeling

universe u

/-! ### Translates of negated cones -/

lemma sub_mem_of_mem_vadd_neg {x z : Plane} {C : Set Plane} (h : z ∈ x +ᵥ -C) : x - z ∈ C := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [Set.mem_neg] at hw
  show x - (x + w) ∈ C
  rw [sub_add_cancel_left]
  exact hw

lemma mem_vadd_neg_of_sub_mem {x z : Plane} {C : Set Plane} (h : x - z ∈ C) : z ∈ x +ᵥ -C :=
  ⟨-(x - z), by rw [Set.mem_neg, neg_neg]; exact h,
    show x + -(x - z) = z by rw [neg_sub, add_sub_cancel]⟩

/-! ### The frame of `q` and compactness of `D^q_-[a, b]` -/

lemma abs_frameS_le {q : Plane} (hq : q ≠ 0) (z : Plane) : |frameS q z| ≤ ‖z‖ := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
  rw [frameS, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ hq']
  calc |⟪z, q⟫_ℝ| ≤ ‖z‖ * ‖q‖ := abs_real_inner_le_norm z q
    _ = ‖q‖ * ‖z‖ := mul_comm _ _

lemma abs_frameT_le {q : Plane} (hq : q ≠ 0) (z : Plane) : |frameT q z| ≤ ‖z‖ := by
  have hq' : 0 < ‖perp q‖ := norm_pos_iff.2 (perp_ne_zero' hq)
  rw [frameT, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ hq']
  calc |⟪z, perp q⟫_ℝ| ≤ ‖z‖ * ‖perp q‖ := abs_real_inner_le_norm z _
    _ = ‖perp q‖ * ‖z‖ := mul_comm _ _

/-- `‖z‖ ≤ |σ(z)| + |τ(z)|` in the orthonormal frame `(q/‖q‖, q^⊥/‖q^⊥‖)`. -/
lemma norm_le_abs_frameS_add_abs_frameT {q : Plane} (hq : q ≠ 0) (z : Plane) :
    ‖z‖ ≤ |frameS q z| + |frameT q z| := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
  rw [frameS, frameT, norm_perp', abs_mul, abs_mul, abs_inv, abs_norm, ← mul_add, le_inv_mul_iff₀ hq']
  linarith [norm_mul_norm_le_abs_add_abs z q, mul_comm ‖q‖ ‖z‖]

/-- The rectangle `D^q_-[a, b]` is compact for `q ≠ 0`. -/
lemma isCompact_lowerRect {q : Plane} (hq : q ≠ 0) (a b : ℝ) : IsCompact (lowerRect q a b) := by
  have hc1 : Continuous fun v : Plane => ‖perp q‖⁻¹ * ⟪v, perp q⟫_ℝ :=
    continuous_const.mul (continuous_id.inner continuous_const)
  have hc2 : Continuous fun v : Plane => ‖q‖⁻¹ * |⟪v, q⟫_ℝ| :=
    continuous_const.mul (continuous_id.inner continuous_const).abs
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const hc1).inter ((isClosed_le hc1 continuous_const).inter
      (isClosed_le hc2 continuous_const))) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := a + b)).subset fun v hv => ?_
  rw [mem_lowerRect_iff] at hv
  rw [mem_closedBall_zero_iff]
  have := norm_le_abs_frameS_add_abs_frameT hq v
  rw [abs_of_nonpos hv.2.1] at this
  linarith [hv.1, hv.2.2]

lemma isCompact_vadd_lowerRect {q : Plane} (hq : q ≠ 0) (x₀ : Plane) (a b : ℝ) :
    IsCompact (x₀ +ᵥ lowerRect q a b) := by
  rw [← Set.image_vadd]
  exact (isCompact_lowerRect hq a b).image (continuous_const_vadd x₀)

/-! ### Choice of `r` and of the factor `λ` -/

/-- From `c < s + g` in `EReal` (`g > 0`): a real `r < s` and `λ ∈ (0, 1)` with `c ≤ r + λ g`. -/
lemma exists_real_lt_and_le_add_mul {s : EReal} {c g : ℝ} (hg : 0 < g) (h : (c : EReal) < s + (g : EReal)) :
    ∃ r : ℝ, (r : EReal) < s ∧ ∃ l : ℝ, 0 < l ∧ l < 1 ∧ c ≤ r + l * g := by
  induction s using EReal.rec with
  | bot => simp at h
  | coe s₀ =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h
    have hg0 : g ≠ 0 := hg.ne'
    set d := s₀ + g - c with hd
    have hd0 : 0 < d := by linarith
    have hdg : 0 < d / (4 * g) := by positivity
    refine ⟨s₀ - d / 4, EReal.coe_lt_coe_iff.2 (by linarith), max (1 / 2) (1 - d / (4 * g)),
      lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith), ?_⟩
    have h1 : (1 - d / (4 * g)) * g ≤ max (1 / 2) (1 - d / (4 * g)) * g :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le
    have h2 : d / (4 * g) * g = d / 4 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hg0]
    linarith
  | top => exact ⟨c, EReal.coe_lt_top c, 1 / 2, by norm_num, by norm_num, by linarith⟩

/-! ### The dynamic programming step -/

/-- **The dynamic programming step**: if `y` sees `x^{+,+}, x^{-,+}` in
`A_{ζ(q)}(q) ∩ int(Q_{±,+}(q'))` and `x^{+,-}, x^{-,-}` in `int(Q_{±,-}(q'))`, then
`u_A(y) ≥ min {u_A(x^{+,+}), u_A(x^{-,+}), u_A(x^{+,-}), u_A(x^{-,-})}` (Proposition 7.3 and Proposition 2.1), here
for a common real lower bound `c` of the four heights. -/
lemma le_heightReal_of_specialPareto (hdur : Thm21DurierStmt) (hdpp : Prop21DPPStmt) {φ : PlanarNorm}
    {ζ R : Plane → ℝ} (hspec : φ.IsSpecialParetoChoice ζ R) {q q' : Plane} (hq : q ∈ φ.offFacetExtremeSet)
    (hq' : q' ∈ Metric.closedBall q (R q) ∩ φ.offFacetExtremeSet) {A : Set Plane} (hA : A.Finite)
    {y xPP xMP xPM xMM : Plane}
    (hPP : xPP - y ∈ conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q'))
    (hMP : xMP - y ∈ conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q'))
    (hPM : xPM - y ∈ interior (quadrantPlusMinus q')) (hMM : xMM - y ∈ interior (quadrantMinusMinus q'))
    {c : ℝ} (h₁ : c ≤ heightReal φ A xPP) (h₂ : c ≤ heightReal φ A xMP) (h₃ : c ≤ heightReal φ A xPM)
    (h₄ : c ≤ heightReal φ A xMM) : c ≤ heightReal φ A y := by
  have hy := hspec.mem_interior_paretoHull hq hq' hPP hMP hPM hMM
  refine le_heightReal_of_min_height_le hA ?_ h₁ h₂ h₃ h₄
  refine le_height_of_mem_interior_paretoHull hdur hdpp hA (Set.toFinite _) hy ?_
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact le_add_right ((min_le_left _ _).trans (min_le_left _ _))
  · exact le_add_right ((min_le_left _ _).trans (min_le_right _ _))
  · exact le_add_right ((min_le_right _ _).trans (min_le_left _ _))
  · exact le_add_right ((min_le_right _ _).trans (min_le_right _ _))

/-! ### The geometric step -/

/-- **The geometric choices** of the proof of Lemma 7.6.
Let `q ≠ 0` lie in the closure of `𝒟`, `r > 0` (the radius `R̄(q)`), `f` be continuous on the open set `U`,
`x₀ + D^q_-[a, b] ⊆ {f > f(x₀)/2}`, `x^{±,+} - z ∈ int(Q_{±,+}(q))` for every `z ∈ x₀ + D^q_-[a, b]`, and
`0 < a' < a`, `0 < b' < b` be rationals (the paper's `a - ν`, `b - ν`). Then there are `x^{+,-}, x^{-,-} ∈ ℚ²` and
`q' ∈ 𝒟 ∩ B(q, r)` such that
* `x^{±,+} - z ∈ int(Q_{±,+}(q'))` for every `z ∈ x₀ + D^q_-[a, b]`;
* `x^{±,-} - x₀ ∈ int(Q_{±,-}(q'))` (at `x₀` in place of `x_n`);
* `x^{±,-} + D^{q'}_-[a', b'] ⊆ x₀ + D^q_-[a, b]`;
* `x^{±,-} + D^{q'}_-[a', b'] ⊆ {f > f(x^{±,-})/2}` (the hypothesis of Lemma 7.7 at the centre `x^{±,-}`, not checked
  in the paper). -/
def Lemma76GeometryStep : Prop :=
  ∀ (𝒟 : Set Plane) (q : Plane), q ∈ closure 𝒟 → q ≠ 0 → ∀ r : ℝ, 0 < r →
  ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → ContinuousOn f U →
  ∀ (x₀ xPP xMP : Plane) (a b : ℝ) (a' b' : ℚ), 0 < (a' : ℝ) → (a' : ℝ) < a → 0 < (b' : ℝ) → (b' : ℝ) < b →
    x₀ +ᵥ lowerRect q a b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
    (∀ z ∈ x₀ +ᵥ lowerRect q a b, xPP - z ∈ interior (quadrantPlusPlus q)) →
    (∀ z ∈ x₀ +ᵥ lowerRect q a b, xMP - z ∈ interior (quadrantMinusPlus q)) →
    ∃ xPM ∈ rationalPoints, ∃ xMM ∈ rationalPoints, ∃ q' ∈ 𝒟, q' ∈ Metric.closedBall q r ∧
      (∀ z ∈ x₀ +ᵥ lowerRect q a b,
        xPP - z ∈ interior (quadrantPlusPlus q') ∧ xMP - z ∈ interior (quadrantMinusPlus q')) ∧
      xPM - x₀ ∈ interior (quadrantPlusMinus q') ∧ xMM - x₀ ∈ interior (quadrantMinusMinus q') ∧
      xPM +ᵥ lowerRect q' a' b' ⊆ x₀ +ᵥ lowerRect q a b ∧ xMM +ᵥ lowerRect q' a' b' ⊆ x₀ +ᵥ lowerRect q a b ∧
      xPM +ᵥ lowerRect q' a' b' ⊆ {x | x ∈ U ∧ f xPM / 2 < f x} ∧
      xMM +ᵥ lowerRect q' a' b' ⊆ {x | x ∈ U ∧ f xMM / 2 < f x}

/-! ### Assembly -/

/-- **Lemma 7.6 from its steps**: Lemma 7.7 (monotone form), Proposition 7.3, the dynamic programming principle
(Proposition 2.1 with Theorem 2.1) and the geometric step. -/
theorem lemma76_of_steps (hdur : Thm21DurierStmt) (hdpp : Prop21DPPStmt) (h73 : Prop73SpecialParetoStmt)
    (h77 : Lemma77MonotoneStmt.{u}) (hgeom : Lemma76GeometryStep) : Lemma76ReducedPlanarGrowthStmt.{u} := by
  intro φ
  obtain ⟨ζ, R, hζR, hspec⟩ := h73 φ
  obtain ⟨𝒟, h𝒟, h𝒟c, h𝒟d⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace φ.offFacetExtremeSet).exists_countable_dense_subset
  obtain ⟨ρ, hρpos, hρmono, hmain⟩ := h77 φ ζ R hζR hspec 𝒟 h𝒟 h𝒟c h𝒟d
  refine ⟨ζ, fun q hq => (hζR q hq).1, fun t => ρ (t / 2), fun t ht => hρpos _ (half_pos ht), ?_⟩
  intro U f hU hUb hf Ω _ P _ X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have := (hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n _)
    simpa using this
  filter_upwards [hfin, hmain U f hU hUb hf Ω P X hX] with ω hfinω h77ω
  intro q hq xMP _ x₀ _ xPP _ a b ha hb hbox hPP hMP
  set u : ℕ → Plane → ℝ := fun n => rescaledHeight φ n (X n ω) with hu
  set K := x₀ +ᵥ lowerRect q a b with hKdef
  have hq0 : q ≠ 0 := φ.ne_zero_of_mem_offFacetExtremeSet hq
  have hx₀K : x₀ ∈ K := self_mem_vadd_lowerRect q x₀ ha.le hb.le
  have hfx₀ : 0 < f x₀ := by have := (hbox hx₀K).2; linarith
  have hPPz : ∀ z ∈ K, xPP - z ∈ conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q) :=
    fun z hz => sub_mem_of_mem_vadd_neg (hPP hz)
  have hMPz : ∀ z ∈ K, xMP - z ∈ conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q) :=
    fun z hz => sub_mem_of_mem_vadd_neg (hMP hz)
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc => ?_
  beta_reduce at hc
  rw [lt_min_iff, lt_min_iff] at hc
  obtain ⟨⟨hcMP, hcPP⟩, hcs⟩ := hc
  have hρ0 : 0 < ρ (f x₀ / 2) := hρpos _ (half_pos hfx₀)
  have hg : 0 < ρ (f x₀ / 2) * Real.sqrt (2 * a * b) :=
    mul_pos hρ0 (Real.sqrt_pos.2 (mul_pos (mul_pos two_pos ha) hb))
  obtain ⟨r, hrs, l, hl0, hl1, hcr⟩ := exists_real_lt_and_le_add_mul hg hcs
  -- rational sides `a' ∈ (λ a, a)`, `b' ∈ (λ b, b)`
  obtain ⟨a', ha'l, ha'a⟩ := exists_rat_btwn (show l * a < a by nlinarith)
  obtain ⟨b', hb'l, hb'b⟩ := exists_rat_btwn (show l * b < b by nlinarith)
  have ha'0 : (0 : ℝ) < a' := lt_trans (mul_pos hl0 ha) ha'l
  have hb'0 : (0 : ℝ) < b' := lt_trans (mul_pos hl0 hb) hb'l
  have hgain : c ≤ r + ρ (f x₀ / 2) * Real.sqrt (2 * a' * b') := by
    have hsq : l * Real.sqrt (2 * a * b) ≤ Real.sqrt (2 * a' * b') := by
      calc l * Real.sqrt (2 * a * b) = Real.sqrt (l ^ 2 * (2 * a * b)) := by
            rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0.le]
        _ ≤ Real.sqrt (2 * a' * b') := Real.sqrt_le_sqrt (by
            nlinarith [mul_le_mul ha'l.le hb'l.le (mul_pos hl0 hb).le ha'0.le])
    have : l * (ρ (f x₀ / 2) * Real.sqrt (2 * a * b)) ≤ ρ (f x₀ / 2) * Real.sqrt (2 * a' * b') := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hsq hρ0.le
    linarith
  -- the geometric choices
  obtain ⟨xPM, hxPMq, xMM, hxMMq, q', hq'𝒟, hq'R, hquad, hPM0, hMM0, hPMK, hMMK, hPMf, hMMf⟩ :=
    hgeom 𝒟 q (h𝒟d hq) hq0 (R q) (hζR q hq).2 U f hU hf.2.2 x₀ xPP xMP a b a' b' ha'0 ha'a hb'0 hb'b hbox
      (fun z hz => (hPPz z hz).2) (fun z hz => (hMPz z hz).2)
  have hq'E : q' ∈ Metric.closedBall q (R q) ∩ φ.offFacetExtremeSet := ⟨hq'R, h𝒟 hq'𝒟⟩
  have ha'Q : (0 : ℚ) < a' := by exact_mod_cast ha'0
  have hb'Q : (0 : ℚ) < b' := by exact_mod_cast hb'0
  -- Lemma 7.7 at the centres `x^{±,-}`
  have E1 := h77ω q hq q' hq'𝒟 xPM hxPMq a' b' ha'Q hb'Q hPMf hq'R xPP xMP
    (fun z hz => mem_vadd_neg_of_sub_mem ⟨(hMPz z (hPMK hz)).1, (hquad z (hPMK hz)).2⟩)
    (fun z hz => mem_vadd_neg_of_sub_mem ⟨(hPPz z (hPMK hz)).1, (hquad z (hPMK hz)).1⟩)
  have E2 := h77ω q hq q' hq'𝒟 xMM hxMMq a' b' ha'Q hb'Q hMMf hq'R xPP xMP
    (fun z hz => mem_vadd_neg_of_sub_mem ⟨(hMPz z (hMMK hz)).1, (hquad z (hMMK hz)).2⟩)
    (fun z hz => mem_vadd_neg_of_sub_mem ⟨(hPPz z (hMMK hz)).1, (hquad z (hMMK hz)).1⟩)
  have E3 : ∀ᶠ n : ℕ in atTop, c < u n xPP := eventually_lt_of_lt_lowerHalfRelaxedLimit hcPP
  have E4 : ∀ᶠ n : ℕ in atTop, c < u n xMP := eventually_lt_of_lt_lowerHalfRelaxedLimit hcMP
  have E5 : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, r < u n z :=
    eventually_forall_lt_of_lt_lowerHalfRelaxedLimit (isCompact_vadd_lowerRect hq0 x₀ a b)
      fun z hz => hrs.trans_le (iInf₂_le z hz)
  -- the ball around `x₀` on which Proposition 7.3 applies
  have hcone : IsOpen (conicNbhd (ζ q) q) :=
    isOpen_lt (continuous_id.inner continuous_const).abs
      (continuous_const.mul (continuous_id.inner continuous_const).abs)
  have hsub : ∀ x : Plane, Continuous fun y : Plane => x - y := fun x => continuous_const.sub continuous_id
  have hVopen : IsOpen {y : Plane | xPP - y ∈ conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q') ∧
      xMP - y ∈ conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q') ∧
      xPM - y ∈ interior (quadrantPlusMinus q') ∧ xMM - y ∈ interior (quadrantMinusMinus q')} :=
    ((hcone.inter isOpen_interior).preimage (hsub xPP)).inter
      (((hcone.inter isOpen_interior).preimage (hsub xMP)).inter
        ((isOpen_interior.preimage (hsub xPM)).inter (isOpen_interior.preimage (hsub xMM))))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hVopen x₀
    ⟨⟨(hPPz x₀ hx₀K).1, (hquad x₀ hx₀K).1⟩, ⟨(hMPz x₀ hx₀K).1, (hquad x₀ hx₀K).2⟩, hPM0, hMM0⟩
  refine le_lowerHalfRelaxedLimit_of_eventually hδ ?_
  filter_upwards [E1, E2, E3, E4, E5, eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 hn0 y hy
  have hA : (X n ω).Finite := hfinω n
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hcoe : ∀ z, u n z = heightReal φ (X n ω) z / Real.sqrt n :=
    fun z => rescaledHeight_eq_div_sqrt φ n _ z
  rw [hcoe] at h3 h4 ⊢
  rw [le_div_iff₀ hsqrt]
  rw [lt_div_iff₀ hsqrt] at h3 h4
  have h5' : ∀ z ∈ K, r * Real.sqrt n ≤ heightReal φ (X n ω) z := fun z hz => by
    have := h5 z hz
    rw [hcoe, lt_div_iff₀ hsqrt] at this
    exact this.le
  -- the bound at the centres `x^{±,-}`
  have hcentre : ∀ x ∈ K, x +ᵥ lowerRect q' a' b' ⊆ K →
      min (min (heightReal φ (X n ω) xPP) (heightReal φ (X n ω) xMP))
        (sInf (heightReal φ (X n ω) '' (x +ᵥ lowerRect q' a' b')) +
          ρ (f x) * Real.sqrt (2 * a' * b' * n)) ≤ heightReal φ (X n ω) x →
      c * Real.sqrt n ≤ heightReal φ (X n ω) x := by
    intro x hxK hsubK hmin
    refine le_trans (le_min (le_min h3.le h4.le) ?_) hmin
    have hne : (x +ᵥ lowerRect q' (a' : ℝ) b').Nonempty := ⟨x, self_mem_vadd_lowerRect q' x ha'0.le hb'0.le⟩
    have hs : r * Real.sqrt n ≤ sInf (heightReal φ (X n ω) '' (x +ᵥ lowerRect q' a' b')) :=
      le_csInf (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact h5' z (hsubK hz))
    have hρx : ρ (f x₀ / 2) ≤ ρ (f x) := hρmono (Set.mem_Ioi.2 (half_pos hfx₀))
      (Set.mem_Ioi.2 ((half_pos hfx₀).trans (hbox hxK).2)) (hbox hxK).2.le
    have hsq : Real.sqrt (2 * a' * b' * n) = Real.sqrt (2 * a' * b') * Real.sqrt n :=
      Real.sqrt_mul (mul_pos (mul_pos two_pos ha'0) hb'0).le _
    rw [hsq]
    have k1 := mul_le_mul_of_nonneg_right hgain hsqrt.le
    have k2 := mul_le_mul_of_nonneg_right hρx (mul_nonneg (Real.sqrt_nonneg (2 * (a' : ℝ) * b')) hsqrt.le)
    linarith
  have hPMn := hcentre xPM (hPMK (self_mem_vadd_lowerRect q' xPM ha'0.le hb'0.le)) hPMK h1
  have hMMn := hcentre xMM (hMMK (self_mem_vadd_lowerRect q' xMM ha'0.le hb'0.le)) hMMK h2
  obtain ⟨hyPP, hyMP, hyPM, hyMM⟩ := hball (by rwa [Metric.mem_ball, dist_eq_norm])
  exact le_heightReal_of_specialPareto hdur hdpp hspec hq hq'E hA hyPP hyMP hyPM hyMM h3.le h4.le hPMn hMMn

end ParetoPeeling
