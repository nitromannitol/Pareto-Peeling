import ParetoPeeling.Steps.Sec7.Lemma76
import ParetoPeeling.Proofs.Sec7.SpecialGrowth

/-! # Proof of Lemma 7.6 (reduced planar growth)

Proof of the geometric step `Lemma76GeometryStep` stated in `ParetoPeeling.Steps.Sec7.Lemma76`
(proof of Lemma 7.6), and **Lemma 7.6**
(`lemma76 : Lemma76ReducedPlanarGrowthStmt`) from Lemma 7.7 (`lemma77Monotone`), Proposition 7.3 (`prop73`), the
dynamic programming principle (`prop21_of_thm21 thm21`) and Theorem 2.1 (`thm21`).

**The geometric step.** With `e_q = q/‖q‖` and the frame coordinates `σ_q, τ_q` (`frameS`, `frameT`):
* the margin is `γ = min((a - a')/8, (b - b')/8, δ_f/8)`, where `f < 2 min_K f` on `B(x₀, δ_f)`
  (`K = x₀ + D^q_-[a, b]` is compact and `min_K f > f(x₀)/2`);
* `x^{±,-} ∈ ℚ²` is `γ`-close to `x₀ ± 2γ e_q - 2γ e_q^⊥`, so `±σ_q(x^{±,-} - x₀), -τ_q(x^{±,-} - x₀) ∈ (γ, 3γ)`;
* `q' ∈ 𝒟` is close to `q`: `‖e_q - e_{q'}‖ < min(γ/(a' + b'), 1/6)` (then the rotated rectangles
  `x^{±,-} + D^{q'}_-[a', b']` stay in `K`, `vadd_lowerRect_subset_vadd_lowerRect`, and the signs of
  `σ_{q'}(x^{±,-} - x₀), τ_{q'}(x^{±,-} - x₀)` are those for `q`), `q' ∈ B(q, R̄(q))`, and
  `x^{±,+} - z ∈ int(Q_{±,+}(q'))` for all `z ∈ K` (tube lemma, `IsCompact.eventually_forall_of_forall_eventually`).
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace Pointwise Topology

namespace ParetoPeeling

universe u

/-! ### The map `q ↦ q^⊥` and the frame -/

lemma continuous_perp : Continuous perp :=
  perpLinearEquiv.toLinearMap.continuous_of_finiteDimensional

lemma perp_sub (x y : Plane) : perp (x - y) = perp x - perp y :=
  map_sub perpLinearEquiv x y

/-- `σ_q(z) = ⟨z, e_q⟩` with the unit vector `e_q = q/‖q‖`. -/
lemma frameS_eq_inner (q z : Plane) : frameS q z = ⟪z, ‖q‖⁻¹ • q⟫_ℝ := by
  rw [frameS, real_inner_smul_right]

/-- `τ_q(z) = ⟨z, e_q^⊥⟩` with the unit vector `e_q = q/‖q‖`. -/
lemma frameT_eq_inner (q z : Plane) : frameT q z = ⟪z, perp (‖q‖⁻¹ • q)⟫_ℝ := by
  rw [frameT, perp_smul, real_inner_smul_right, norm_perp']

lemma abs_frameS_sub_frameS_le (q q' z : Plane) :
    |frameS q z - frameS q' z| ≤ ‖z‖ * ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ := by
  rw [frameS_eq_inner, frameS_eq_inner, ← inner_sub_right]
  exact abs_real_inner_le_norm _ _

lemma abs_frameT_sub_frameT_le (q q' z : Plane) :
    |frameT q z - frameT q' z| ≤ ‖z‖ * ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ := by
  rw [frameT_eq_inner, frameT_eq_inner, ← inner_sub_right, ← perp_sub,
    ← norm_perp' (‖q‖⁻¹ • q - ‖q'‖⁻¹ • q')]
  exact abs_real_inner_le_norm _ _

lemma frameS_smul_add_smul_perp {q : Plane} (hq : q ≠ 0) (s t : ℝ) :
    frameS q (s • q + t • perp q) = s * ‖q‖ := by
  have hq' : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have h0 : ⟪perp q, q⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_self_perp q
  rw [frameS, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h0]
  field_simp
  ring

lemma frameT_smul_add_smul_perp {q : Plane} (hq : q ≠ 0) (s t : ℝ) :
    frameT q (s • q + t • perp q) = t * ‖q‖ := by
  have hq' : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  rw [frameT, norm_perp', inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_perp,
    inner_perp_perp, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Frame coordinates of a point `γ`-close to `x₀ + (s/‖q‖) q + (t/‖q‖) q^⊥`. -/
lemma abs_frame_sub_lt_of_norm_sub_lt {q : Plane} (hq : q ≠ 0) {x₀ x : Plane} {s t γ : ℝ}
    (h : ‖x - (x₀ + ((s / ‖q‖) • q + (t / ‖q‖) • perp q))‖ < γ) :
    |frameS q (x - x₀) - s| < γ ∧ |frameT q (x - x₀) - t| < γ := by
  have hq' : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  obtain ⟨Y, hY⟩ : ∃ Y, Y = x₀ + ((s / ‖q‖) • q + (t / ‖q‖) • perp q) := ⟨_, rfl⟩
  rw [← hY] at h
  have hS : frameS q (Y - x₀) = s := by
    rw [hY, add_sub_cancel_left, frameS_smul_add_smul_perp hq, div_mul_cancel₀ _ hq']
  have hT : frameT q (Y - x₀) = t := by
    rw [hY, add_sub_cancel_left, frameT_smul_add_smul_perp hq, div_mul_cancel₀ _ hq']
  have e1 : frameS q (x - x₀) - s = frameS q (x - Y) := by
    have h1 := frameS_sub q x x₀
    have h2 := frameS_sub q x Y
    have h3 := frameS_sub q Y x₀
    linarith
  have e2 : frameT q (x - x₀) - t = frameT q (x - Y) := by
    have h1 := frameT_sub q x x₀
    have h2 := frameT_sub q x Y
    have h3 := frameT_sub q Y x₀
    linarith
  rw [e1, e2]
  exact ⟨(abs_frameS_le hq _).trans_lt h, (abs_frameT_le hq _).trans_lt h⟩

/-! ### Interiors of the quadrants -/

lemma inner_pos_of_mem_interior {S : Set Plane} {d v : Plane} (hd : d ≠ 0) (hS : ∀ w ∈ S, 0 ≤ ⟪w, d⟫_ℝ)
    (hv : v ∈ interior S) : 0 < ⟪v, d⟫_ℝ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v hv
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hc : 0 < ε / 2 / ‖d‖ := div_pos (half_pos hε) hd'
  have hw : v - (ε / 2 / ‖d‖) • d ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, div_mul_cancel₀ _ hd'.ne']
    linarith
  have h := hS _ (interior_subset (hball hw))
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have h2 : ε / 2 / ‖d‖ * ‖d‖ ^ 2 = ε / 2 * ‖d‖ := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hd'.ne']
  nlinarith [mul_pos (half_pos hε) hd']

lemma inner_pos_of_mem_interior_quadrantPlusPlus {q v : Plane} (hq : q ≠ 0)
    (hv : v ∈ interior (quadrantPlusPlus q)) : 0 < ⟪v, q⟫_ℝ ∧ 0 < ⟪v, perp q⟫_ℝ :=
  ⟨inner_pos_of_mem_interior hq (fun _ hw => hw.1) hv,
    inner_pos_of_mem_interior (perp_ne_zero' hq) (fun _ hw => hw.2) hv⟩

lemma inner_neg_of_mem_interior_quadrantMinusPlus {q v : Plane} (hq : q ≠ 0)
    (hv : v ∈ interior (quadrantMinusPlus q)) : ⟪v, q⟫_ℝ < 0 ∧ 0 < ⟪v, perp q⟫_ℝ := by
  refine ⟨?_, inner_pos_of_mem_interior (perp_ne_zero' hq) (fun _ hw => hw.2) hv⟩
  have := inner_pos_of_mem_interior (neg_ne_zero.2 hq)
    (fun w hw => by rw [inner_neg_right]; linarith [hw.1]) hv
  rw [inner_neg_right] at this
  linarith

lemma mem_interior_quadrantPlusPlus_of_lt {q v : Plane} (h1 : 0 < ⟪v, q⟫_ℝ) (h2 : 0 < ⟪v, perp q⟫_ℝ) :
    v ∈ interior (quadrantPlusPlus q) := by
  have hopen : IsOpen ({w : Plane | 0 < ⟪w, q⟫_ℝ} ∩ {w | 0 < ⟪w, perp q⟫_ℝ}) :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
      (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  refine interior_maximal ?_ hopen (Set.mem_inter h1 h2)
  intro w hw
  exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩

lemma mem_interior_quadrantMinusPlus_of_lt {q v : Plane} (h1 : ⟪v, q⟫_ℝ < 0) (h2 : 0 < ⟪v, perp q⟫_ℝ) :
    v ∈ interior (quadrantMinusPlus q) := by
  have hopen : IsOpen ({w : Plane | ⟪w, q⟫_ℝ < 0} ∩ {w | 0 < ⟪w, perp q⟫_ℝ}) :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  refine interior_maximal ?_ hopen (Set.mem_inter h1 h2)
  intro w hw
  exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩

/-! ### Rational points and rotated rectangles -/

/-- `ℚ²` is dense in `ℝ²`. -/
lemma exists_mem_rationalPoints_norm_sub_lt (y : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ rationalPoints, ‖x - y‖ < ε := by
  obtain ⟨r₁, h₁l, h₁r⟩ := exists_rat_btwn (show y 0 - ε / 2 < y 0 + ε / 2 by linarith)
  obtain ⟨r₂, h₂l, h₂r⟩ := exists_rat_btwn (show y 1 - ε / 2 < y 1 + ε / 2 by linarith)
  refine ⟨pt r₁ r₂, ⟨r₁, r₂, rfl⟩, ?_⟩
  have hsq := norm_sq_eq_coord (pt (r₁ : ℝ) r₂ - y)
  have e0 : (pt (r₁ : ℝ) r₂ - y) 0 = r₁ - y 0 := by simp
  have e1 : (pt (r₁ : ℝ) r₂ - y) 1 = r₂ - y 1 := by simp
  rw [e0, e1] at hsq
  have hlt : ‖pt (r₁ : ℝ) r₂ - y‖ ^ 2 < ε ^ 2 := by nlinarith
  nlinarith [norm_nonneg (pt (r₁ : ℝ) r₂ - y)]

/-- **Rotated rectangles**: if `‖e_q - e_{q'}‖ (a' + b') ≤ γ` and `x` lies in
`x₀ + {|σ_q| ≤ b - b' - γ, -(a - a') + γ ≤ τ_q ≤ -γ}`, then `x + D^{q'}_-[a', b'] ⊆ x₀ + D^q_-[a, b]`. -/
lemma vadd_lowerRect_subset_vadd_lowerRect {q q' : Plane} (hq' : q' ≠ 0) {x₀ x : Plane} {a b a' b' γ : ℝ}
    (hη : ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ * (a' + b') ≤ γ)
    (hS : |frameS q (x - x₀)| ≤ b - b' - γ) (hT₁ : frameT q (x - x₀) ≤ -γ)
    (hT₂ : -(a - a') + γ ≤ frameT q (x - x₀)) :
    x +ᵥ lowerRect q' a' b' ⊆ x₀ +ᵥ lowerRect q a b := by
  intro z hz
  rw [mem_vadd_set_iff_sub_mem, mem_lowerRect_iff] at hz ⊢
  obtain ⟨hT1, hT2, hSb⟩ := hz
  have hw : ‖z - x‖ ≤ a' + b' := by
    have := norm_le_abs_frameS_add_abs_frameT hq' (z - x)
    rw [abs_of_nonpos hT2] at this
    linarith
  have hprod : ‖z - x‖ * ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ ≤ γ := by
    calc _ ≤ (a' + b') * ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ γ := by rw [mul_comm]; exact hη
  obtain ⟨hdS1, hdS2⟩ := abs_le.1 (abs_frameS_sub_frameS_le q q' (z - x))
  obtain ⟨hdT1, hdT2⟩ := abs_le.1 (abs_frameT_sub_frameT_le q q' (z - x))
  obtain ⟨hS1, hS2⟩ := abs_le.1 hS
  obtain ⟨hSb1, hSb2⟩ := abs_le.1 hSb
  have eS : frameS q (z - x₀) = frameS q (z - x) + frameS q (x - x₀) := by
    rw [frameS_sub, frameS_sub, frameS_sub]; ring
  have eT : frameT q (z - x₀) = frameT q (z - x) + frameT q (x - x₀) := by
    rw [frameT_sub, frameT_sub, frameT_sub]; ring
  rw [eS, eT, abs_le]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### The geometric step -/

theorem lemma76GeometryStep_holds : Lemma76GeometryStep := by
  intro 𝒟 q hq𝒟 hq r hr U f hU hf x₀ xPP xMP a b a' b' ha' ha'a hb' hb'b hbox hPP hMP
  set K := x₀ +ᵥ lowerRect q a b with hKdef
  have hKc : IsCompact K := isCompact_vadd_lowerRect hq x₀ a b
  have hx₀K : x₀ ∈ K := self_mem_vadd_lowerRect q x₀ (by linarith) (by linarith)
  -- `min_K f > f(x₀)/2`
  obtain ⟨zm, hzmK, hzm⟩ := hKc.exists_isMinOn ⟨x₀, hx₀K⟩ (hf.mono fun z hz => (hbox hz).1)
  have hm : f x₀ / 2 < f zm := (hbox hzmK).2
  have hmK : ∀ z ∈ K, f zm ≤ f z := fun z hz => isMinOn_iff.1 hzm z hz
  -- continuity of `f` at `x₀`
  obtain ⟨δf, hδf, hfδ⟩ : ∃ δ > 0, ∀ y, ‖y - x₀‖ < δ → f y < 2 * f zm := by
    have hcont : ContinuousAt f x₀ := hf.continuousAt (hU.mem_nhds (hbox hx₀K).1)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      ((hcont.tendsto).eventually (eventually_lt_nhds (show f x₀ < 2 * f zm by linarith)))
    exact ⟨δ, hδ, fun y hy => h (by rwa [dist_eq_norm])⟩
  -- the margin `γ`
  obtain ⟨γ, hγ, hγa, hγb, hγδ⟩ : ∃ γ : ℝ, 0 < γ ∧ 8 * γ ≤ a - a' ∧ 8 * γ ≤ b - b' ∧ 8 * γ ≤ δf := by
    refine ⟨min (min ((a - a') / 8) ((b - b') / 8)) (δf / 8),
      lt_min (lt_min (by linarith) (by linarith)) (by linarith), ?_, ?_, ?_⟩
    · have := min_le_left (min ((a - a') / 8) ((b - b') / 8)) (δf / 8)
      have := min_le_left ((a - a') / 8) ((b - b') / 8)
      linarith
    · have := min_le_left (min ((a - a') / 8) ((b - b') / 8)) (δf / 8)
      have := min_le_right ((a - a') / 8) ((b - b') / 8)
      linarith
    · have := min_le_right (min ((a - a') / 8) ((b - b') / 8)) (δf / 8)
      linarith
  -- the rational centres `x^{±,-}`
  obtain ⟨xPM, hxPMq, hxPM⟩ := exists_mem_rationalPoints_norm_sub_lt
    (x₀ + (((2 * γ) / ‖q‖) • q + ((-(2 * γ)) / ‖q‖) • perp q)) hγ
  obtain ⟨xMM, hxMMq, hxMM⟩ := exists_mem_rationalPoints_norm_sub_lt
    (x₀ + (((-(2 * γ)) / ‖q‖) • q + ((-(2 * γ)) / ‖q‖) • perp q)) hγ
  obtain ⟨hSPM, hTPM⟩ := abs_frame_sub_lt_of_norm_sub_lt hq hxPM
  obtain ⟨hSMM, hTMM⟩ := abs_frame_sub_lt_of_norm_sub_lt hq hxMM
  obtain ⟨hSPM1, hSPM2⟩ := abs_lt.1 hSPM
  obtain ⟨hTPM1, hTPM2⟩ := abs_lt.1 hTPM
  obtain ⟨hSMM1, hSMM2⟩ := abs_lt.1 hSMM
  obtain ⟨hTMM1, hTMM2⟩ := abs_lt.1 hTMM
  have hnPM : ‖xPM - x₀‖ < 6 * γ := by
    have h0 := norm_le_abs_frameS_add_abs_frameT hq (xPM - x₀)
    have h1 : |frameS q (xPM - x₀)| < 3 * γ := abs_lt.2 ⟨by linarith, by linarith⟩
    have h2 : |frameT q (xPM - x₀)| < 3 * γ := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  have hnMM : ‖xMM - x₀‖ < 6 * γ := by
    have h0 := norm_le_abs_frameS_add_abs_frameT hq (xMM - x₀)
    have h1 : |frameS q (xMM - x₀)| < 3 * γ := abs_lt.2 ⟨by linarith, by linarith⟩
    have h2 : |frameT q (xMM - x₀)| < 3 * γ := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  -- the conditions on `q'` near `q`
  have hab' : 0 < (a' : ℝ) + b' := by linarith
  have hη : 0 < min (γ / ((a' : ℝ) + b')) (1 / 6) := lt_min (div_pos hγ hab') (by norm_num)
  have hcont_e : ContinuousAt (fun q' : Plane => ‖q'‖⁻¹ • q') q :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hq)).smul continuousAt_id
  have Ee : ∀ᶠ q' in 𝓝 q, ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ < min (γ / ((a' : ℝ) + b')) (1 / 6) := by
    filter_upwards [Metric.tendsto_nhds.1 hcont_e _ hη] with q' hq'
    rwa [dist_eq_norm, norm_sub_rev] at hq'
  have Eball : ∀ᶠ q' in 𝓝 q, q' ∈ Metric.closedBall q r := Metric.closedBall_mem_nhds q hr
  have Ene : ∀ᶠ q' in 𝓝 q, q' ≠ 0 := eventually_ne_nhds hq
  have Equad : ∀ᶠ q' in 𝓝 q, ∀ z ∈ K, (0 < ⟪xPP - z, q'⟫_ℝ ∧ 0 < ⟪xPP - z, perp q'⟫_ℝ) ∧
      (⟪xMP - z, q'⟫_ℝ < 0 ∧ 0 < ⟪xMP - z, perp q'⟫_ℝ) := by
    refine hKc.eventually_forall_of_forall_eventually fun z hz => ?_
    obtain ⟨h1, h2⟩ := inner_pos_of_mem_interior_quadrantPlusPlus hq (hPP z hz)
    obtain ⟨h3, h4⟩ := inner_neg_of_mem_interior_quadrantMinusPlus hq (hMP z hz)
    have c1 : Continuous fun p : Plane × Plane => ⟪xPP - p.2, p.1⟫_ℝ :=
      (continuous_const.sub continuous_snd).inner continuous_fst
    have c2 : Continuous fun p : Plane × Plane => ⟪xPP - p.2, perp p.1⟫_ℝ :=
      (continuous_const.sub continuous_snd).inner (continuous_perp.comp continuous_fst)
    have c3 : Continuous fun p : Plane × Plane => ⟪xMP - p.2, p.1⟫_ℝ :=
      (continuous_const.sub continuous_snd).inner continuous_fst
    have c4 : Continuous fun p : Plane × Plane => ⟪xMP - p.2, perp p.1⟫_ℝ :=
      (continuous_const.sub continuous_snd).inner (continuous_perp.comp continuous_fst)
    exact (((c1.tendsto (q, z)).eventually (lt_mem_nhds h1)).and
        ((c2.tendsto (q, z)).eventually (lt_mem_nhds h2))).and
      (((c3.tendsto (q, z)).eventually (eventually_lt_nhds h3)).and
        ((c4.tendsto (q, z)).eventually (lt_mem_nhds h4)))
  obtain ⟨q', hq'𝒟, hq'e, hq'R, hq'0, hq'quad⟩ :=
    ((mem_closure_iff_frequently.1 hq𝒟).and_eventually (Ee.and (Eball.and (Ene.and Equad)))).exists
  have hη1 : ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ * ((a' : ℝ) + b') < γ :=
    (lt_div_iff₀ hab').1 (lt_min_iff.1 hq'e).1
  have hη2 : ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ < 1 / 6 := (lt_min_iff.1 hq'e).2
  -- the frame of `q'` at `x^{±,-} - x₀`
  have hPMd : ‖xPM - x₀‖ * ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ < γ := by
    have := mul_lt_mul'' hnPM hη2 (norm_nonneg _) (norm_nonneg _)
    linarith
  have hMMd : ‖xMM - x₀‖ * ‖‖q‖⁻¹ • q - ‖q'‖⁻¹ • q'‖ < γ := by
    have := mul_lt_mul'' hnMM hη2 (norm_nonneg _) (norm_nonneg _)
    linarith
  obtain ⟨hdSPM1, hdSPM2⟩ := abs_le.1 (abs_frameS_sub_frameS_le q q' (xPM - x₀))
  obtain ⟨hdTPM1, hdTPM2⟩ := abs_le.1 (abs_frameT_sub_frameT_le q q' (xPM - x₀))
  obtain ⟨hdSMM1, hdSMM2⟩ := abs_le.1 (abs_frameS_sub_frameS_le q q' (xMM - x₀))
  obtain ⟨hdTMM1, hdTMM2⟩ := abs_le.1 (abs_frameT_sub_frameT_le q q' (xMM - x₀))
  have hPM' : xPM - x₀ ∈ interior (quadrantPlusMinus q') :=
    mem_interior_quadrantPlusMinus_of_lt (inner_pos_of_frameS_pos (by linarith))
      (inner_perp_neg_of_frameT_neg (by linarith))
  have hMM' : xMM - x₀ ∈ interior (quadrantMinusMinus q') :=
    mem_interior_quadrantMinusMinus_of_lt (inner_neg_of_frameS_neg (by linarith))
      (inner_perp_neg_of_frameT_neg (by linarith))
  -- the rotated rectangles
  have hPMK : xPM +ᵥ lowerRect q' a' b' ⊆ K :=
    vadd_lowerRect_subset_vadd_lowerRect hq'0 hη1.le (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      (by linarith)
  have hMMK : xMM +ᵥ lowerRect q' a' b' ⊆ K :=
    vadd_lowerRect_subset_vadd_lowerRect hq'0 hη1.le (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      (by linarith)
  have hfPM : f xPM < 2 * f zm := hfδ xPM (by linarith)
  have hfMM : f xMM < 2 * f zm := hfδ xMM (by linarith)
  refine ⟨xPM, hxPMq, xMM, hxMMq, q', hq'𝒟, hq'R, fun z hz =>
    ⟨mem_interior_quadrantPlusPlus_of_lt (hq'quad z hz).1.1 (hq'quad z hz).1.2,
      mem_interior_quadrantMinusPlus_of_lt (hq'quad z hz).2.1 (hq'quad z hz).2.2⟩,
    hPM', hMM', hPMK, hMMK, fun z hz => ⟨(hbox (hPMK hz)).1, ?_⟩, fun z hz => ⟨(hbox (hMMK hz)).1, ?_⟩⟩
  · have := hmK z (hPMK hz); linarith
  · have := hmK z (hMMK hz); linarith

/-! ### Lemma 7.6 -/

/-- **Lemma 7.6** (`lemma:reduced-planar-growth`), with
`ζ` from Proposition 7.3 and `ρ(t) = ρ₇₇(t/2)` from the monotone Lemma 7.7; see `lemma76_of_steps` for the
deviations from the printed proof. -/
theorem lemma76 : Lemma76ReducedPlanarGrowthStmt.{u} :=
  lemma76_of_steps thm21 (prop21_of_thm21 thm21) (prop73 thm21) lemma77Monotone lemma76GeometryStep_holds

end ParetoPeeling
