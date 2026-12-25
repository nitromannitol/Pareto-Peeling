import ParetoPeeling.Steps.Sec7.Lemma72

/-! # Lemma 7.2 (`lemma:degenerate-directions-dual-2`) from Lemma 7.6

Proofs of the steps of `ParetoPeeling.Steps.Sec7.Lemma72` and the resulting forms of Lemma 7.2,
with Lemma 7.6
(`lemma:reduced-planar-growth`, `Lemma76ReducedPlanarGrowthStmt`) as an explicit hypothesis:

* `lemma72GradientPartStep` — eq. `eq:gradient-part`: if `ξ ≠ 0` and `⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` for all `p ∈ 𝒩*`, then
  `q = -φ(ξ^⊥)⁻¹ ξ^⊥ ∈ ℰ̃`. Here `φ(q) = 1` and `⟨ξ, q⟩ = 0`; if `q = c v_p - d w_p ∈ 𝒬_p` (`c, d ≥ 0`,
  eq. `eq:normball-facets`), then `c ⟨ξ, v_p⟩ = d ⟨ξ, w_p⟩`, which with `⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` forces `c = d = 0`,
  i.e. `q = 0`; so `q` lies in no facet cone, and a point of `{φ = 1}` in no facet cone is extreme (`mem_extremeSet_or_mem_facetCone`).
* `lemma72ConeStep` — eqs. `E: tedious geometric thing 1, 2` with `D^q[μ, μ]` read as `D^q_-[μ, μ]`
  (`D^q[μ, μ]` is not defined in the article), for `μ = ζ/(2(1 + ζ))`.
* `lemma72TaylorStep` — the second-order Taylor bound: `Dψ` is `C¹`, hence Lipschitz, near `x₀`, and the mean value
  inequality applies to `ψ - Dψ(x₀)` on `B(x₀, ‖h‖)`.
* `lemma72Exists : Lemma76ReducedPlanarGrowthStmt → Lemma72DualTwoExistsStmt` (the attained form, used by the
  reduction of Proposition 7.1) and `lemma72 : Lemma76ReducedPlanarGrowthStmt → Lemma72DualTwoStmt` (as printed).
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

universe u

namespace DualTwo

/-- `⟨v, q⟩ > 0`, `⟨v, q^⊥⟩ > 0` put `v` in `int(Q_{+,+}(q))`. -/
lemma mem_interior_quadrantPlusPlus_of_lt {q v : Plane} (h1 : 0 < ⟪v, q⟫_ℝ)
    (h2 : 0 < ⟪v, perp q⟫_ℝ) : v ∈ interior (quadrantPlusPlus q) := by
  have hopen : IsOpen ({w : Plane | 0 < ⟪w, q⟫_ℝ} ∩ {w | 0 < ⟪w, perp q⟫_ℝ}) :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
      (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  refine interior_maximal ?_ hopen (Set.mem_inter h1 h2)
  intro w hw
  exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩

/-- `⟨v, q⟩ < 0`, `⟨v, q^⊥⟩ > 0` put `v` in `int(Q_{-,+}(q))`. -/
lemma mem_interior_quadrantMinusPlus_of_lt {q v : Plane} (h1 : ⟪v, q⟫_ℝ < 0)
    (h2 : 0 < ⟪v, perp q⟫_ℝ) : v ∈ interior (quadrantMinusPlus q) := by
  have hopen : IsOpen ({w : Plane | ⟪w, q⟫_ℝ < 0} ∩ {w | 0 < ⟪w, perp q⟫_ℝ}) :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (continuous_id.inner continuous_const))
  refine interior_maximal ?_ hopen (Set.mem_inter h1 h2)
  intro w hw
  exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩

/-- `y - d ∈ S` gives `d ∈ y - S` (`y +ᵥ -S`). -/
lemma mem_vadd_neg_of_sub_mem {y d : Plane} {S : Set Plane} (h : y - d ∈ S) : d ∈ y +ᵥ -S :=
  Set.mem_vadd_set.2 ⟨-(y - d), Set.mem_neg.2 (by rw [neg_neg]; exact h), by rw [vadd_eq_add]; abel⟩

/-- For `y = 2ε‖q‖⁻¹(σ q + (z/2) q^⊥)`: `⟨y, q⟩ = 2εσ‖q‖` and `⟨y, q^⊥⟩ = εz‖q‖`. -/
lemma frame_point_inner {q : Plane} (hq : q ≠ 0) (ε z σ : ℝ) :
    ⟪(2 * ε * ‖q‖⁻¹) • (σ • q + (z / 2) • perp q), q⟫_ℝ = 2 * ε * σ * ‖q‖ ∧
      ⟪(2 * ε * ‖q‖⁻¹) • (σ • q + (z / 2) • perp q), perp q⟫_ℝ = ε * z * ‖q‖ := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have h0 : ⟪q, perp q⟫_ℝ = 0 := inner_self_perp q
  have h0' : ⟪perp q, q⟫_ℝ = 0 := by rw [real_inner_comm]; exact h0
  constructor
  · rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h0',
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  · rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h0,
      real_inner_self_eq_norm_sq, norm_perp_eq]
    field_simp
    ring

end DualTwo

open DualTwo in
/-- Eq. `eq:gradient-part`, proved: `q = -φ(ξ^⊥)⁻¹ ξ^⊥ ∈ ℰ̃` when
`ξ ≠ 0` and `⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` for every `p ∈ 𝒩*`. -/
theorem lemma72GradientPartStep : Lemma72GradientPartStep := by
  intro φ ξ hξ hneg
  have hlam : 0 < φ (perp ξ) := φ.apply_pos (perp_ne_zero hξ)
  set q := -(φ (perp ξ))⁻¹ • perp ξ with hq
  have hφq : φ q = 1 := by
    rw [hq, map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hlam,
      inv_mul_cancel₀ hlam.ne']
  have hξq : ⟪ξ, q⟫_ℝ = 0 := by
    rw [hq, real_inner_smul_right, inner_self_perp, mul_zero]
  have hnot : ∀ p ∈ φ.cornerSet, q ∉ φ.facetCone p := by
    intro p hp hqp
    obtain ⟨-, -, -, hcone⟩ := PlanarNorm.isFlatConeBasis_flatW_flatV hp
    rw [hcone] at hqp
    obtain ⟨c, d, hc, hd, hcd⟩ := hqp
    have h0 : c * ⟪ξ, φ.flatV p⟫_ℝ - d * ⟪ξ, φ.flatW p⟫_ℝ = 0 := by
      rw [← hξq, hcd, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hn := hneg p hp
    have hc0 : c = 0 := by
      by_contra hc0
      have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have h1 : c * (⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ) = d * ⟪ξ, φ.flatW p⟫_ℝ ^ 2 := by
        linear_combination ⟪ξ, φ.flatW p⟫_ℝ * h0
      linarith [mul_neg_of_pos_of_neg hcpos hn, mul_nonneg hd (sq_nonneg ⟪ξ, φ.flatW p⟫_ℝ)]
    have hd0 : d = 0 := by
      rw [hc0, zero_mul, zero_sub, neg_eq_zero] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · rw [h, mul_zero] at hn
        exact absurd hn (lt_irrefl 0)
    have hq0 : q = 0 := by rw [hcd, hc0, hd0, zero_smul, zero_smul, sub_zero]
    rw [hq0, map_zero] at hφq
    exact zero_ne_one hφq
  refine ⟨?_, ?_⟩
  · rcases mem_extremeSet_or_mem_facetCone φ hφq with h | ⟨p, hp, hqp⟩
    · exact h
    · exact absurd hqp (hnot p hp)
  · simp only [Set.mem_iUnion, not_exists]
    exact hnot

open DualTwo in
/-- Eqs. `E: tedious geometric thing 1, 2`, proved with
`D^q[μ, μ]` read as `D^q_-[μ, μ]` (`D^q[μ, μ]` is not defined in the
article) and `μ = ζ/(2(1 + ζ))`. In the frame `{q, q^⊥}`, a point
`d ∈ D^q_-[με, με]` has `|⟨d, q⟩| ≤ με‖q‖` and `-με‖q‖ ≤ ⟨d, q^⊥⟩ ≤ 0`, so `y - d`, `y = 2ε‖q‖⁻¹(±q + (ζ/2) q^⊥)`,
has `±⟨y - d, q⟩ ≥ (2 - μ)ε‖q‖ > 0` and `0 < ⟨y - d, q^⊥⟩ ≤ (ζ + μ)ε‖q‖ < ζ(2 - μ)ε‖q‖` (as `μ(1 + ζ) < ζ`). -/
theorem lemma72ConeStep : Lemma72ConeStep := by
  intro q hq ζ hζ
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = ζ / (2 * (1 + ζ)) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμdef]; positivity
  have hμζ : μ * (1 + ζ) = ζ / 2 := by rw [hμdef]; field_simp
  have hμ1 : μ < 1 := by rw [hμdef, div_lt_one (by positivity)]; linarith
  refine ⟨μ, hμ0, hμ1, fun ε hε => ?_⟩
  have hεn : 0 < ε * ‖q‖ := mul_pos hε hn
  have key := mul_lt_mul_of_pos_left (show μ * (1 + ζ) < ζ by linarith) hεn
  have key2 := mul_lt_mul_of_pos_right hμ1 hεn
  have hεζ : 0 < ε * ζ * ‖q‖ := by positivity
  have hbd : ∀ d ∈ lowerRect q (μ * ε) (μ * ε),
      -(μ * ε * ‖q‖) ≤ ⟪d, perp q⟫_ℝ ∧ ⟪d, perp q⟫_ℝ ≤ 0 ∧ |⟪d, q⟫_ℝ| ≤ μ * ε * ‖q‖ := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := hd
    rw [norm_perp_eq] at h1 h2
    have e1 := (le_inv_mul_iff₀ hn).1 h1
    have e2 := (inv_mul_le_iff₀ hn).1 h2
    have e3 := (inv_mul_le_iff₀ hn).1 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  constructor
  · intro d hd
    obtain ⟨ht1, ht2, hs⟩ := hbd d hd
    have hs' := abs_le.1 hs
    obtain ⟨hy1, hy2⟩ := frame_point_inner hq ε ζ 1
    rw [one_smul] at hy1 hy2
    apply mem_vadd_neg_of_sub_mem
    have hα : ⟪(2 * ε * ‖q‖⁻¹) • (q + (ζ / 2) • perp q) - d, q⟫_ℝ = 2 * ε * 1 * ‖q‖ - ⟪d, q⟫_ℝ := by
      rw [inner_sub_left, hy1]
    have hβ : ⟪(2 * ε * ‖q‖⁻¹) • (q + (ζ / 2) • perp q) - d, perp q⟫_ℝ =
        ε * ζ * ‖q‖ - ⟪d, perp q⟫_ℝ := by
      rw [inner_sub_left, hy2]
    have hαpos : 0 < 2 * ε * 1 * ‖q‖ - ⟪d, q⟫_ℝ := by linarith
    have hβpos : 0 < ε * ζ * ‖q‖ - ⟪d, perp q⟫_ℝ := by linarith
    refine ⟨?_, mem_interior_quadrantPlusPlus_of_lt (by rw [hα]; exact hαpos)
      (by rw [hβ]; exact hβpos)⟩
    show |_| < ζ * |_|
    rw [hα, hβ, abs_of_pos hαpos, abs_of_pos hβpos]
    linarith [mul_le_mul_of_nonneg_left hs'.2 hζ.le]
  · intro d hd
    obtain ⟨ht1, ht2, hs⟩ := hbd d hd
    have hs' := abs_le.1 hs
    obtain ⟨hy1, hy2⟩ := frame_point_inner hq ε ζ (-1)
    rw [neg_one_smul] at hy1 hy2
    apply mem_vadd_neg_of_sub_mem
    have hα : ⟪(2 * ε * ‖q‖⁻¹) • (-q + (ζ / 2) • perp q) - d, q⟫_ℝ =
        2 * ε * (-1) * ‖q‖ - ⟪d, q⟫_ℝ := by
      rw [inner_sub_left, hy1]
    have hβ : ⟪(2 * ε * ‖q‖⁻¹) • (-q + (ζ / 2) • perp q) - d, perp q⟫_ℝ =
        ε * ζ * ‖q‖ - ⟪d, perp q⟫_ℝ := by
      rw [inner_sub_left, hy2]
    have hαneg : 2 * ε * (-1) * ‖q‖ - ⟪d, q⟫_ℝ < 0 := by linarith
    have hβpos : 0 < ε * ζ * ‖q‖ - ⟪d, perp q⟫_ℝ := by linarith
    refine ⟨?_, mem_interior_quadrantMinusPlus_of_lt (by rw [hα]; exact hαneg)
      (by rw [hβ]; exact hβpos)⟩
    show |_| < ζ * |_|
    rw [hα, hβ, abs_of_neg hαneg, abs_of_pos hβpos]
    linarith [mul_le_mul_of_nonneg_left hs'.1 hζ.le]

/-- The second-order Taylor bound, proved: `ψ` is `C²` near `x₀`,
so `Dψ` is Lipschitz (constant `K`) on `B(x₀, r)`, and the mean value inequality for `ψ - Dψ(x₀)` on `B(x₀, ‖h‖)`
gives `|ψ(x₀ + h) - ψ(x₀) - ⟨Dψ(x₀), h⟩| ≤ K ‖h‖ ‖h‖`. -/
theorem lemma72TaylorStep : Lemma72TaylorStep := by
  intro ψ x₀ hψ
  obtain ⟨V, hV, hψV⟩ := hψ
  have hc : ContDiffAt ℝ 2 ψ x₀ := by
    have h2 := (contDiffOn_infty.1 hψV 2).contDiffAt hV
    exact_mod_cast h2
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) x₀ := hc.fderiv_right (by rw [one_add_one_eq_two])
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ ψ y := by
    filter_upwards [interior_mem_nhds.2 hV] with y hy
    exact (hψV.contDiffAt (mem_interior_iff_mem_nhds.1 hy)).differentiableAt (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem ht hd)
  refine ⟨(K : ℝ) + 1, by positivity, r, hr, fun h hh => ?_⟩
  have hsub : Metric.closedBall x₀ ‖h‖ ⊆ Metric.closedBall x₀ r :=
    Metric.closedBall_subset_closedBall hh
  have hx₀t : x₀ ∈ t := (hball (Metric.mem_closedBall_self hr.le)).1
  have key := (convex_closedBall x₀ ‖h‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := ψ)
    (φ := fderiv ℝ ψ x₀) (C := K * ‖h‖)
    (fun y hy => (hball (hsub hy)).2)
    (fun y hy => by
      have e := hK.dist_le_mul y (hball (hsub hy)).1 x₀ hx₀t
      rw [dist_eq_norm, dist_eq_norm] at e
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact e.trans (mul_le_mul_of_nonneg_left hy K.2))
    (Metric.mem_closedBall_self (norm_nonneg h))
    (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  rw [add_sub_cancel_left] at key
  have hg : ⟪gradient ψ x₀, h⟫_ℝ = fderiv ℝ ψ x₀ h := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hg, ← Real.norm_eq_abs]
  have hh0 : 0 ≤ ‖h‖ * ‖h‖ := mul_self_nonneg _
  calc ‖ψ (x₀ + h) - ψ x₀ - fderiv ℝ ψ x₀ h‖ ≤ K * ‖h‖ * ‖h‖ := key
    _ ≤ ((K : ℝ) + 1) * ‖h‖ ^ 2 := by linarith

/-- **Lemma 7.2, attained form** (`Lemma72DualTwoExistsStmt`),
from Lemma 7.6 (`Lemma76ReducedPlanarGrowthStmt`): on an event of probability one, if `ψ` touches `u_*`
from below at `x₀ ∈ U` and `Dψ(x₀) ≠ 0`, some `p ∈ 𝒩*` has `⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0`. -/
theorem lemma72Exists (h76 : Lemma76ReducedPlanarGrowthStmt.{u}) : Lemma72DualTwoExistsStmt.{u} :=
  lemma72Exists_of_steps lemma72GradientPartStep lemma72ConeStep lemma72TaylorStep h76

/-- **Lemma 7.2 as printed** (`Lemma72DualTwoStmt`), from
Lemma 7.6: `sup_{p ∈ 𝒩*} ⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0` (`EReal` supremum). -/
theorem lemma72 (h76 : Lemma76ReducedPlanarGrowthStmt.{u}) : Lemma72DualTwoStmt.{u} :=
  lemma72_of_exists (lemma72Exists h76)

end ParetoPeeling
