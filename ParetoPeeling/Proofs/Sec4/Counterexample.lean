import ParetoPeeling.Steps.Sec4.Prop46
import ParetoPeeling.Proofs.Sec4.Comparison

/-!
# Proposition 4.6: proofs of the steps

`prop46FlatBasisStep_holds` and `prop46TestGradientStep_holds` prove the two steps of
`ParetoPeeling.Steps.Sec4.Prop46`, and `prop46 : Prop46CounterexampleStmt` is Proposition 4.6
(`prop:counterexample`), with Lemma 4.4 from `lemma44_comparison`.

* Flat-cone bases. For a basis `(w, v)` of eq. `eq:normball-facets`, `a = v/φ(v)` and `b = -w/φ(w)`
  are two distinct points of `{φ = 1} ∩ 𝒬_p` whose midpoint is in `𝒬_p`, where `φ = ⟨·, p⟩`, so the midpoint is on
  `{φ = 1}`. Since `‖·‖₂` is strictly convex and `‖·‖₂ ≤ φ`, the midpoint has `‖·‖₂ < 1`, hence `√2 |x₁| = 1`
  there, which forces `a₁ = b₁ = ±1/√2` (`counterexample_midpoint`). Then `p = (1/a₁, 0)`, both points
  `(a₁, ±1/√2)` are in `𝒬_p`, and writing them as nonnegative combinations of `a, b` gives `{a₂, b₂} = {±1/√2}`.
* Test functions: `w_N` is `½`-Lipschitz in `x₂` (`counterexampleSubsolution_vert`), so the one-sided
  slopes of `t ↦ ψ(x₀ + t e₂)` at `0` are bounded by `½`.
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

/-- If two points `a ≠ b` of the unit ball of `φ(x) = max(√2 |x₁|, ‖x‖₂)` have their midpoint on the unit sphere,
then `a₁ = b₁` and `2 a₁² = 1`. -/
lemma counterexample_midpoint {a b : Plane} (hab : a ≠ b) (ha : counterexampleNorm a ≤ 1)
    (hb : counterexampleNorm b ≤ 1) (hm : counterexampleNorm ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = 1) :
    a 0 = b 0 ∧ 2 * a 0 ^ 2 = 1 := by
  rw [counterexampleNorm_apply] at ha hb hm
  have hna : ‖a‖ ≤ 1 := (le_max_right _ _).trans ha
  have hnb : ‖b‖ ≤ 1 := (le_max_right _ _).trans hb
  have hlt : ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖ < 1 :=
    norm_combo_lt_of_ne hna hnb hab (by norm_num) (by norm_num) (by norm_num)
  have h1 : Real.sqrt 2 * |((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) 0| = 1 := by
    rcases le_total (Real.sqrt 2 * |((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) 0|)
      ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖ with h | h
    · rw [max_eq_right h] at hm; linarith
    · rw [max_eq_left h] at hm; exact hm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
  have hA := (le_max_left _ _).trans ha
  have hB := (le_max_left _ _).trans hb
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hA' : |Real.sqrt 2 * a 0| ≤ 1 := by rw [abs_mul, abs_of_pos hr]; exact hA
  have hB' : |Real.sqrt 2 * b 0| ≤ 1 := by rw [abs_mul, abs_of_pos hr]; exact hB
  have hAB : |Real.sqrt 2 * a 0 + Real.sqrt 2 * b 0| = 2 := by
    have e : Real.sqrt 2 * a 0 + Real.sqrt 2 * b 0 = 2 * (Real.sqrt 2 * (1 / 2 * a 0 + 1 / 2 * b 0)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos hr, h1]; norm_num
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA'
  obtain ⟨hB1, hB2⟩ := abs_le.mp hB'
  have key : Real.sqrt 2 * a 0 = Real.sqrt 2 * b 0 ∧ (Real.sqrt 2 * a 0) ^ 2 = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hAB with h | h
    · have e1 : Real.sqrt 2 * a 0 = 1 := by linarith
      have e2 : Real.sqrt 2 * b 0 = 1 := by linarith
      rw [e1, e2]; norm_num
    · have e1 : Real.sqrt 2 * a 0 = -1 := by linarith
      have e2 : Real.sqrt 2 * b 0 = -1 := by linarith
      rw [e1, e2]; norm_num
  refine ⟨mul_left_cancel₀ hr.ne' key.1, ?_⟩
  have := key.2
  rw [mul_pow, hr2] at this
  exact this

/-- If a convex combination of `x, y ≤ σ` equals `σ`, then `x = σ` or `y = σ`. -/
lemma eq_or_eq_of_convex_combo_eq {c d x y σ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) (hx : x ≤ σ)
    (hy : y ≤ σ) (h : c * x + d * y = σ) : x = σ ∨ y = σ := by
  by_contra hne
  rw [not_or] at hne
  have hx' : x < σ := lt_of_le_of_ne hx hne.1
  have hy' : y < σ := lt_of_le_of_ne hy hne.2
  have e : c * σ + d * σ = σ := by rw [← add_mul, hcd, one_mul]
  rcases hc.lt_or_eq with hc' | hc'
  · linarith [mul_lt_mul_of_pos_left hx' hc', mul_le_mul_of_nonneg_left hy hd]
  · subst hc'
    have hd1 : d = 1 := by linarith
    subst hd1
    linarith

/-- A flat-cone basis `(w, v)` of `φ(x) = max(√2 |x₁|, ‖x‖₂)` gives two distinct points `a = v/φ(v)`,
`b = -w/φ(w)` of `{φ = 1}` with `⟨a, p⟩ = ⟨b, p⟩ = 1` whose midpoint is on `{φ = 1}`. -/
lemma counterexample_flatBasis_points {p w v : Plane} (h : counterexampleNorm.IsFlatConeBasis p w v) :
    ∃ α β : ℝ, ∃ a b : Plane, 0 < α ∧ 0 < β ∧ v = α • a ∧ w = -(β • b) ∧ counterexampleNorm a = 1 ∧
      counterexampleNorm b = 1 ∧ ⟪a, p⟫_ℝ = 1 ∧ ⟪b, p⟫_ℝ = 1 ∧ a ≠ b ∧
      counterexampleNorm ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = 1 := by
  obtain ⟨hw, hv, hcr, hQ⟩ := h
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨α, hαdef⟩ : ∃ α, α = counterexampleNorm v := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, β = counterexampleNorm w := ⟨_, rfl⟩
  have hα : 0 < α := hαdef ▸ counterexampleNorm.apply_pos hv0
  have hβ : 0 < β := hβdef ▸ counterexampleNorm.apply_pos hw0
  have hmemQ : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      ⟪c • v - d • w, p⟫_ℝ = counterexampleNorm (c • v - d • w) := by
    intro c d hc hd
    have : c • v - d • w ∈ counterexampleNorm.facetCone p := by rw [hQ]; exact ⟨c, d, hc, hd, rfl⟩
    exact this
  have hvp : ⟪v, p⟫_ℝ = α := by
    have := hmemQ 1 0 zero_le_one le_rfl
    rwa [one_smul, zero_smul, sub_zero, ← hαdef] at this
  have hwp : ⟪-w, p⟫_ℝ = β := by
    have := hmemQ 0 1 le_rfl zero_le_one
    rwa [one_smul, zero_smul, zero_sub, map_neg_eq_map, ← hβdef] at this
  refine ⟨α, β, α⁻¹ • v, β⁻¹ • (-w), hα, hβ, by rw [smul_inv_smul₀ hα.ne'],
    by rw [smul_inv_smul₀ hβ.ne', neg_neg], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hα, ← hαdef, inv_mul_cancel₀ hα.ne']
  · rw [map_smul_eq_mul, map_neg_eq_map, Real.norm_eq_abs, abs_inv, abs_of_pos hβ, ← hβdef,
      inv_mul_cancel₀ hβ.ne']
  · rw [real_inner_smul_left, hvp, inv_mul_cancel₀ hα.ne']
  · rw [real_inner_smul_left, hwp, inv_mul_cancel₀ hβ.ne']
  · intro h
    have h0 := congrArg (fun x : Plane => x 0) h
    have h1 := congrArg (fun x : Plane => x 1) h
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, mul_neg] at h0 h1
    have hzero : α⁻¹ * cross w v = 0 := by
      calc α⁻¹ * cross w v = w 0 * (α⁻¹ * v 1) - w 1 * (α⁻¹ * v 0) := by unfold cross; ring
        _ = w 0 * (-(β⁻¹ * w 1)) - w 1 * (-(β⁻¹ * w 0)) := by rw [h0, h1]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hzero with h' | h'
    · exact (inv_ne_zero hα.ne') h'
    · linarith
  · have hm_eq : (1 / 2 : ℝ) • (α⁻¹ • v) + (1 / 2 : ℝ) • (β⁻¹ • -w) = (α⁻¹ / 2) • v - (β⁻¹ / 2) • w := by
      refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] <;> ring
    have h := hmemQ (α⁻¹ / 2) (β⁻¹ / 2) (by positivity) (by positivity)
    rw [← hm_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hvp,
      real_inner_smul_left, hwp, inv_mul_cancel₀ hα.ne', inv_mul_cancel₀ hβ.ne'] at h
    linarith

/-- The points `(s, ±|s|)`, `2s² = 1`, lie on `{φ = 1}` for `φ(x) = max(√2 |x₁|, ‖x‖₂)`, hence in the facet cone
`𝒬_p` of `p = (1/s, 0)`. -/
lemma pt_mem_facetCone_counterexample {p : Plane} {s τ : ℝ} (hp1 : p 1 = 0) (hsp : s * p 0 = 1)
    (hs : 2 * s ^ 2 = 1) (hτ : τ ^ 2 = s ^ 2) : pt s τ ∈ counterexampleNorm.facetCone p := by
  have hφe : counterexampleNorm (pt s τ) = 1 := by
    rw [counterexampleNorm_apply]
    have hs1 : Real.sqrt 2 * |s| = 1 := by
      have h2 : (Real.sqrt 2 * |s|) ^ 2 = 1 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; exact hs
      exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).mp h2
    have hn1 : ‖pt s τ‖ = 1 := by
      have h2 : ‖pt s τ‖ ^ 2 = 1 := by
        rw [norm_sq_eq_coord, pt_zero, pt_one]; linear_combination hτ + hs
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h2
    rw [pt_zero, hs1, hn1, max_self]
  show ⟪pt s τ, p⟫_ℝ = counterexampleNorm (pt s τ)
  rw [hφe, inner_eq_coord, hp1, pt_zero, pt_one, mul_zero, add_zero, hsp]

/-- **Step** `Prop46FlatBasisStep`: the flat-cone bases of `φ(x) = max(√2 |x₁|, ‖x‖₂)`. -/
theorem prop46FlatBasisStep_holds : Prop46FlatBasisStep := by
  intro p w v hbasis
  obtain ⟨α, β, a, b, hα, hβ, hva, hwb, hφa, hφb, hap, hbp, hab, hm⟩ := counterexample_flatBasis_points hbasis
  have hQ := hbasis.2.2.2
  obtain ⟨h0eq, hs⟩ := counterexample_midpoint hab hφa.le hφb.le hm
  have h1ne : a 1 ≠ b 1 := fun h => hab (plane_ext_iff.mpr ⟨h0eq, h⟩)
  rw [inner_eq_coord] at hap hbp
  have hp1 : p 1 = 0 := by
    have : (a 1 - b 1) * p 1 = 0 := by rw [h0eq] at hap; linear_combination hap - hbp
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h1ne
    · exact h
  rw [hp1, mul_zero, add_zero] at hap
  have hsqa : a 0 ^ 2 + a 1 ^ 2 ≤ 1 := by
    have h := norm_sq_eq_coord a
    have hn : ‖a‖ ≤ 1 := by
      have := counterexampleNorm_apply a; rw [hφa] at this; exact this ▸ le_max_right _ _
    nlinarith [norm_nonneg a]
  have hsqb : b 0 ^ 2 + b 1 ^ 2 ≤ 1 := by
    have h := norm_sq_eq_coord b
    have hn : ‖b‖ ≤ 1 := by
      have := counterexampleNorm_apply b; rw [hφb] at this; exact this ▸ le_max_right _ _
    nlinarith [norm_nonneg b]
  have ha0 : a 0 ≠ 0 := by rintro h; rw [h] at hs; norm_num at hs
  have hσ : 0 < |a 0| := abs_pos.mpr ha0
  have hσ2 : |a 0| ^ 2 = a 0 ^ 2 := sq_abs _
  have hboundA : -|a 0| ≤ a 1 ∧ a 1 ≤ |a 0| :=
    abs_le_of_sq_le_sq' (by rw [hσ2]; linarith) hσ.le
  have hboundB : -|a 0| ≤ b 1 ∧ b 1 ≤ |a 0| :=
    abs_le_of_sq_le_sq' (by rw [hσ2, h0eq]; rw [h0eq] at hs; linarith) hσ.le
  -- the endpoints `(a₁, ±|a₁|)` of the facet are nonnegative combinations of `a, b`
  have hendpoint : ∀ τ : ℝ, τ ^ 2 = a 0 ^ 2 →
      ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c + d = 1 ∧ c * a 1 + d * b 1 = τ := by
    intro τ hτ
    have hmem := pt_mem_facetCone_counterexample hp1 hap hs hτ
    rw [hQ] at hmem
    obtain ⟨c, d, hc, hd, he⟩ := hmem
    have he0 := congrArg (fun x : Plane => x 0) he
    have he1 := congrArg (fun x : Plane => x 1) he
    rw [hva, hwb] at he0 he1
    simp only [pt_zero, pt_one, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at he0 he1
    refine ⟨c * α, d * β, by positivity, by positivity, ?_, by linear_combination -he1⟩
    have : (c * α + d * β - 1) * a 0 = 0 := by rw [← h0eq] at he0; linear_combination -he0
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h ha0
  obtain ⟨c, d, hc, hd, hcd, hplus⟩ := hendpoint (|a 0|) hσ2
  obtain ⟨c', d', hc', hd', hcd', hminus⟩ := hendpoint (-|a 0|) (by rw [neg_sq, hσ2])
  have hP := eq_or_eq_of_convex_combo_eq hc hd hcd hboundA.2 hboundB.2 hplus
  have hM := eq_or_eq_of_convex_combo_eq hc' hd' hcd' (by linarith [hboundA.1]) (by linarith [hboundB.1])
    (show c' * (-a 1) + d' * (-b 1) = |a 0| by linarith)
  have hb1 : b 1 = -a 1 := by
    rcases hP with hP | hP <;> rcases hM with hM | hM <;> linarith
  have ht : 2 * a 1 ^ 2 = 1 := by
    rcases hP with hP | hP
    · rw [hP, hσ2]; exact hs
    · have : a 1 = -|a 0| := by linarith
      rw [this, neg_sq, hσ2]; exact hs
  refine ⟨a 0, a 1, α, β, hα, hβ, hs, ht, ?_, ?_⟩
  · rw [hva]
    refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one]
  · rw [hwb]
    refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;>
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one, h0eq, hb1] <;> ring

/-- **Step** `Prop46TestGradientStep`: `|∂₂ψ(x₀)| ≤ ½` for a smooth `ψ` touching `w_N` from above. -/
theorem prop46TestGradientStep_holds : Prop46TestGradientStep := by
  intro N x₀ ψ hψ ⟨r, hr, hle, heq⟩
  have hdiff : DifferentiableAt ℝ ψ x₀ := hψ.differentiableAt
  have hcoord : fderiv ℝ ψ x₀ (pt 0 1) = gradient ψ x₀ 1 := by
    calc fderiv ℝ ψ x₀ (pt 0 1) = ⟪gradient ψ x₀, pt 0 1⟫_ℝ :=
          (InnerProductSpace.toDual_symm_apply).symm
      _ = gradient ψ x₀ 1 := by rw [inner_eq_coord]; simp
  have hline : HasDerivAt (fun t : ℝ => ψ (x₀ + t • pt 0 1)) (gradient ψ x₀ 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x₀ + t • pt 0 1) (pt 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (pt 0 1 : Plane)).const_add x₀
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ x₀) (x₀ + (0 : ℝ) • pt 0 1) := by
      simpa using hdiff.hasFDerivAt
    rw [← hcoord]
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have he : ‖(pt 0 1 : Plane)‖ = 1 := by
    have h := norm_sq_eq_coord (pt 0 1)
    simp only [pt_zero, pt_one, mul_zero, mul_one, zero_add] at h
    have := norm_nonneg (pt 0 1 : Plane)
    nlinarith
  have key : ∀ t : ℝ, |t| ≤ r → ψ x₀ - |t| / 2 ≤ ψ (x₀ + t • pt 0 1) := by
    intro t ht
    have hmem : x₀ + t • pt 0 1 ∈ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_eq_abs]
      exact ht
    have h1 := hle _ hmem
    have h2 := counterexampleSubsolution_vert N x₀ t
    rw [heq]
    linarith
  have hlow : -(1 / 2) ≤ gradient ψ x₀ 1 := by
    refine ge_of_tendsto hline.tendsto_slope_zero_right ?_
    filter_upwards [Ioc_mem_nhdsGT hr] with t ht
    obtain ⟨ht0, htr⟩ := ht
    have h := key t (by rw [abs_of_pos ht0]; exact htr)
    rw [abs_of_pos ht0] at h
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [le_inv_mul_iff₀ ht0]
    linarith
  have hhigh : gradient ψ x₀ 1 ≤ 1 / 2 := by
    refine le_of_tendsto hline.tendsto_slope_zero_left ?_
    filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hr)] with t ht
    obtain ⟨htr, ht0⟩ := ht
    have h := key t (by rw [abs_of_neg ht0]; linarith)
    rw [abs_of_neg ht0] at h
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    calc t⁻¹ * (ψ (x₀ + t • pt 0 1) - ψ x₀) ≤ t⁻¹ * (t / 2) :=
          mul_le_mul_of_nonpos_left (by linarith) (inv_nonpos.mpr ht0.le)
      _ = 1 / 2 := by have := ht0.ne; field_simp
  exact abs_le.mpr ⟨hlow, hhigh⟩

/-- **Proposition 4.6** (`prop:counterexample`): for
`U = (-1, 1)²`, `φ(x) = max(√2 |x₁|, ‖x‖₂)` and `f ≡ 1`, `U` is not compatible with `φ` and eq. `eq:eikonal` has
no viscosity solution. Unconditional (Lemma 4.4 is `lemma44_comparison`). -/
theorem prop46 : Prop46CounterexampleStmt :=
  prop46_of_steps prop46FlatBasisStep_holds prop46TestGradientStep_holds lemma44_comparison

end ParetoPeeling
