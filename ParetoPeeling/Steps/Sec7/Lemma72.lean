import ParetoPeeling.Statements.Section7
import ParetoPeeling.Steps.Sec7.Prop74

/-! # Steps of the proof of Lemma 7.2 (`lemma:degenerate-directions-dual-2`)

Division into steps of the printed proof of Lemma 7.2, which deduces the lemma
from Lemma 7.6 (`lemma:reduced-planar-growth`, `Lemma76ReducedPlanarGrowthStmt`, an explicit
hypothesis here). Write `ξ = Dψ(x₀) ≠ 0` for the gradient of a smooth `ψ` touching `u_*` from below at `x₀ ∈ U`.
The proof argues by contradiction from "`⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` for every `p ∈ 𝒩*`", so it proves the attained form
`Lemma72DualTwoExistsStmt` (some `p ∈ 𝒩*` has `⟨ξ, v_p⟩⟨ξ, w_p⟩ ≥ 0`), from which the printed form
`Lemma72DualTwoStmt` (`sup_{p ∈ 𝒩*} ⟨ξ, v_p⟩⟨ξ, w_p⟩ ≥ 0`) follows (`lemma72_of_exists`). The converse fails when `𝒩*`
is infinite (see `ParetoPeeling.Steps.Sec7.Prop71`).

The steps:
* `Lemma72GradientPartStep` — eq. `eq:gradient-part`: if `ξ ≠ 0` and `⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` for
  every `p ∈ 𝒩*`, then `q = -φ(ξ^⊥)⁻¹ ξ^⊥ ∈ ℰ̃`. Only this direction of the "equivalence" claimed
  is used (and true).
* `Lemma72ConeStep` — eqs. `E: tedious geometric thing 1` and `E: tedious geometric thing 2`:
  there is `μ ∈ (0, 1)` with `D^q_-[με, με] ⊆ 2ε‖q‖⁻¹(±q + (ζ/2) q^⊥) - A_ζ(q) ∩ int(Q_{±,+}(q))` for every `ε > 0`.
  **Reading (corrected).** The rectangle `D^q[μ, μ]` is not defined in the paper (only `D^q_-[a, b]`
  is); it is read as `D^q_-[μ, μ]`, which is what the application (with `a = ε² ≤ με = b`) needs, and the
  inclusion then holds for `μ < ζ/(1 + ζ)` (the proof takes `μ = ζ/(2(1 + ζ))`). "By symmetry" is the
  reflection `⟨·, q⟩ ↦ -⟨·, q⟩` of the frame `{q, q^⊥}`, which preserves `D^q_-[a, b]` and `A_ζ(q)` and exchanges
  `Q_{+,+}(q)` and `Q_{-,+}(q)`; no symmetry of `ℰ̃` is needed since both inclusions are for the same `q`.
* `Lemma72TaylorStep` — the second-order Taylor bound behind "for some `C > 0`":
  `|ψ(x₀ + h) - ψ(x₀) - ⟨Dψ(x₀), h⟩| ≤ K ‖h‖²` for `‖h‖ ≤ r`.

Main results:
* `lemma72Exists_of_steps`: the steps and Lemma 7.6 give `Lemma72DualTwoExistsStmt`. With `a = ε²`, `b = με`,
  `x^{±,+} = x₀ + 2ε‖q‖⁻¹(±q + (ζ(q)/2) q^⊥)`: `u_*(x^{±,+}) ≥ ψ(x^{±,+}) ≥ u_*(x₀) + c₁ ε - C ε²` and
  `min_{x₀ + D^q_-[ε², με]} u_* ≥ u_*(x₀) - C ε²`, while Lemma 7.6 adds `ρ(f(x₀)) √(2μ) ε^{3/2}`; for small `ε` all three
  terms of the minimum exceed `u_*(x₀)`, a contradiction. The hypotheses `x₀ + D^q_-[a, b] ⊆ {f > f(x₀)/2}` and
  `x^{±,+} ∈ U` of Lemma 7.6, left implicit, hold for small `ε` by continuity of `f` and openness of `U`.
* `lemma72_of_exists : Lemma72DualTwoExistsStmt → Lemma72DualTwoStmt`.
* `PlanarNorm.offFacetExtremeSet_eq_empty_of_isPolyhedral`: the remark (`ℰ̃ = ∅` for polyhedral `φ`).
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

universe u

/-! ### The steps -/

/-- Eq. `eq:gradient-part` (via Propositions 2.3 and 2.4): if
`ξ ≠ 0` and `⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` for every `p ∈ 𝒩*`, then `q = -φ(ξ^⊥)⁻¹ ξ^⊥` lies in `ℰ̃`. -/
def Lemma72GradientPartStep : Prop :=
  ∀ (φ : PlanarNorm) (ξ : Plane), ξ ≠ 0 →
    (∀ p ∈ φ.cornerSet, ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ < 0) →
      -(φ (perp ξ))⁻¹ • perp ξ ∈ φ.offFacetExtremeSet

/-- Eqs. `E: tedious geometric thing 1` and `E: tedious geometric thing 2`,
with `D^q[μ, μ]` read as `D^q_-[μ, μ]` (corrected): for `q ≠ 0` and `ζ > 0` there is
`μ ∈ (0, 1)` such that, for every `ε > 0`,
`D^q_-[με, με] ⊆ 2ε‖q‖⁻¹(q + (ζ/2) q^⊥) - A_ζ(q) ∩ int(Q_{+,+}(q))` and
`D^q_-[με, με] ⊆ 2ε‖q‖⁻¹(-q + (ζ/2) q^⊥) - A_ζ(q) ∩ int(Q_{-,+}(q))`. -/
def Lemma72ConeStep : Prop :=
  ∀ q : Plane, q ≠ 0 → ∀ ζ : ℝ, 0 < ζ → ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ ε : ℝ, 0 < ε →
    lowerRect q (μ * ε) (μ * ε) ⊆
        ((2 * ε * ‖q‖⁻¹) • (q + (ζ / 2) • perp q)) +ᵥ
          -(conicNbhd ζ q ∩ interior (quadrantPlusPlus q)) ∧
      lowerRect q (μ * ε) (μ * ε) ⊆
        ((2 * ε * ‖q‖⁻¹) • (-q + (ζ / 2) • perp q)) +ᵥ
          -(conicNbhd ζ q ∩ interior (quadrantMinusPlus q))

/-- The second-order Taylor bound used for the constant `C` of the paper: a
smooth `ψ` near `x₀` satisfies `|ψ(x₀ + h) - ψ(x₀) - ⟨Dψ(x₀), h⟩| ≤ K ‖h‖²` for `‖h‖ ≤ r`, some `K, r > 0`. -/
def Lemma72TaylorStep : Prop :=
  ∀ (ψ : Plane → ℝ) (x₀ : Plane), IsSmoothTestFunctionAt ψ x₀ →
    ∃ K : ℝ, 0 < K ∧ ∃ r : ℝ, 0 < r ∧ ∀ h : Plane, ‖h‖ ≤ r →
      |ψ (x₀ + h) - ψ x₀ - ⟪gradient ψ x₀, h⟫_ℝ| ≤ K * ‖h‖ ^ 2

/-! ### Frame computations -/

namespace DualTwo

/-- `‖q^⊥‖ = ‖q‖`. -/
lemma norm_perp_eq (q : Plane) : ‖perp q‖ = ‖q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [perp, pt, Fin.sum_univ_two, add_comm]

/-- `(q^⊥)^⊥ = -q`. -/
lemma perp_perp_eq (q : Plane) : perp (perp q) = -q := by
  rw [plane_ext_iff]; simp

/-- `D^q_-[a, b] ⊆ D^q_-[a', b']` for `a ≤ a'`, `b ≤ b'`. -/
lemma lowerRect_mono {q : Plane} {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    lowerRect q a b ⊆ lowerRect q a' b' := fun _ ⟨h1, h2, h3⟩ => ⟨by linarith, h2, by linarith⟩

/-- A point `d ∈ D^q_-[a, b]` has `⟨d, q^⊥⟩ ≥ -a‖q‖` and `‖d‖² ≤ a² + b²`. -/
lemma lowerRect_bounds {q d : Plane} (hq : q ≠ 0) {a b : ℝ} (hd : d ∈ lowerRect q a b) :
    -(a * ‖q‖) ≤ ⟪d, perp q⟫_ℝ ∧ ‖d‖ ^ 2 ≤ a ^ 2 + b ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hd
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
  rw [norm_perp_eq] at h1 h2
  have ht := (le_inv_mul_iff₀ hn).1 h1
  have ht0 := (inv_mul_le_iff₀ hn).1 h2
  have hs := (inv_mul_le_iff₀ hn).1 h3
  have hP := inner_sq_add_inner_perp_sq d q
  have hs2 : ⟪d, q⟫_ℝ ^ 2 ≤ (‖q‖ * b) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have ht2 : ⟪d, perp q⟫_ℝ ^ 2 ≤ (‖q‖ * a) ^ 2 := by nlinarith
  refine ⟨by linarith, ?_⟩
  have h4 : ‖d‖ ^ 2 * ‖q‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * ‖q‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- For `y = 2ε‖q‖⁻¹(σ q + (z/2) q^⊥)` with `σ² = 1`: `‖y‖² = ε²(4 + z²)` and `⟨q^⊥, y⟩ = εz‖q‖`. -/
lemma frame_point {q : Plane} (hq : q ≠ 0) (ε z σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖(2 * ε * ‖q‖⁻¹) • (σ • q + (z / 2) • perp q)‖ ^ 2 = ε ^ 2 * (4 + z ^ 2) ∧
      ⟪perp q, (2 * ε * ‖q‖⁻¹) • (σ • q + (z / 2) • perp q)⟫_ℝ = ε * z * ‖q‖ := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have h0 : ⟪q, perp q⟫_ℝ = 0 := inner_self_perp q
  have h0' : ⟪perp q, q⟫_ℝ = 0 := by rw [real_inner_comm]; exact h0
  constructor
  · rw [norm_smul, mul_pow, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, h0, norm_perp_eq]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, hσ, mul_zero, add_zero]
    field_simp
    ring
  · rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0',
      real_inner_self_eq_norm_sq, norm_perp_eq]
    field_simp
    ring

/-- The contradiction of the paper, for a fixed realization: `u` is
`u_*(ω)`, `ψ` touches it from below at `x₀ ∈ U`, `Dψ(x₀) = λ q^⊥` with `λ > 0` and `q ≠ 0`, and `h76` is the
conclusion of Lemma 7.6 at this `q`, with `z = ζ(q)` and `g = ρ(f(x₀))`. -/
lemma lemma72_absurd (hC : Lemma72ConeStep) (hT : Lemma72TaylorStep) {U : Set Plane} {f : Plane → ℝ}
    (hU : IsOpen U) (hf : IsAdmissibleDensity U f) {u : Plane → EReal} {ψ : Plane → ℝ} {x₀ q : Plane}
    (hx₀ : x₀ ∈ U) (hψ : IsSmoothTestFunctionAt ψ x₀) (htouch : TouchesFromBelowEReal ψ u x₀)
    (hq : q ≠ 0) {z g lam : ℝ} (hz : 0 < z) (hg : 0 < g) (hlam : 0 < lam)
    (hξ : gradient ψ x₀ = lam • perp q)
    (h76 : ∀ xMP ∈ U, ∀ xPP ∈ U, ∀ a b : ℝ, 0 < a → 0 < b →
      x₀ +ᵥ lowerRect q a b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
      x₀ +ᵥ lowerRect q a b ⊆ xPP +ᵥ -(conicNbhd z q ∩ interior (quadrantPlusPlus q)) →
      x₀ +ᵥ lowerRect q a b ⊆ xMP +ᵥ -(conicNbhd z q ∩ interior (quadrantMinusPlus q)) →
        min (min (u xMP) (u xPP))
            ((⨅ x ∈ x₀ +ᵥ lowerRect q a b, u x) + ((g * Real.sqrt (2 * a * b) : ℝ) : EReal)) ≤ u x₀) :
    False := by
  obtain ⟨μ, hμ, hμ1, hcone⟩ := hC q hq z hz
  obtain ⟨K, hK, r₂, hr₂, htaylor⟩ := hT ψ x₀ hψ
  obtain ⟨r₁, hr₁, hle, heq⟩ := htouch
  have hfx₀ : 0 < f x₀ := hf.2.1 x₀ hx₀
  have hev : ∀ᶠ y in 𝓝 x₀, y ∈ U ∧ f x₀ / 2 < f y :=
    Filter.Eventually.and (hU.mem_nhds hx₀)
      ((hf.2.2.continuousAt (hU.mem_nhds hx₀)).eventually (lt_mem_nhds (half_lt_self hfx₀)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨R, hR, hRδ, hR1, hR2⟩ : ∃ R : ℝ, 0 < R ∧ R < δ ∧ R ≤ r₁ ∧ R ≤ r₂ :=
    ⟨min (δ / 2) (min r₁ r₂), lt_min (half_pos hδ) (lt_min hr₁ hr₂),
      (min_le_left _ _).trans_lt (half_lt_self hδ), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- every displacement of norm `≤ R` is admissible
  have hgood : ∀ h : Plane, ‖h‖ ≤ R →
      (x₀ + h ∈ U ∧ f x₀ / 2 < f (x₀ + h)) ∧
        ψ x₀ + ⟪gradient ψ x₀, h⟫_ℝ - K * ‖h‖ ^ 2 ≤ ψ (x₀ + h) ∧
          ((ψ (x₀ + h) : ℝ) : EReal) ≤ u (x₀ + h) := by
    intro h hh
    refine ⟨hball _ ?_, ?_, hle _ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    · have := htaylor h (hh.trans hR2)
      linarith [neg_abs_le (ψ (x₀ + h) - ψ x₀ - ⟪gradient ψ x₀, h⟫_ℝ)]
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh.trans hR1
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = lam * ‖q‖ + 2 * K := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  obtain ⟨ε, hε, hεμ, hεR, hε3, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < μ ∧ ε < R / (2 + z) ∧
      ε < lam * z * ‖q‖ / (K * (4 + z ^ 2)) ∧ ε < 2 * g ^ 2 * μ / c ^ 2 := by
    have h1 : 0 < R / (2 + z) := by positivity
    have h2 : 0 < lam * z * ‖q‖ / (K * (4 + z ^ 2)) := by positivity
    have h3 : 0 < 2 * g ^ 2 * μ / c ^ 2 := by positivity
    have hm := lt_min (lt_min hμ h1) (lt_min h2 h3)
    exact ⟨_, half_pos hm, (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hε1 : ε < 1 := hεμ.trans hμ1
  have hεR' : ε * (2 + z) < R := (lt_div_iff₀ (by positivity)).1 hεR
  have hε3' : ε * (K * (4 + z ^ 2)) < lam * z * ‖q‖ := (lt_div_iff₀ (by positivity)).1 hε3
  have hε4' : ε * c ^ 2 < 2 * g ^ 2 * μ := (lt_div_iff₀ (by positivity)).1 hε4
  -- norms `≤ ε (2 + z)` are admissible
  have hsmall : ∀ h : Plane, ‖h‖ ^ 2 ≤ ε ^ 2 * (4 + z ^ 2) → ‖h‖ ≤ R := by
    intro h hh
    have h1 : (ε * (2 + z)) ^ 2 - ε ^ 2 * (4 + z ^ 2) = 4 * z * ε ^ 2 := by ring
    have h2 : (ε * (2 + z)) ^ 2 < R ^ 2 := pow_lt_pow_left₀ hεR' (by positivity) two_ne_zero
    have h3 : 0 ≤ 4 * z * ε ^ 2 := by positivity
    exact le_of_pow_le_pow_left₀ two_ne_zero hR.le (by linarith)
  -- the two points `x^{±,+}`
  obtain ⟨hPn, hPi⟩ := frame_point hq ε z 1 (by norm_num)
  obtain ⟨hMn, hMi⟩ := frame_point hq ε z (-1) (by norm_num)
  rw [one_smul] at hPn hPi
  rw [neg_one_smul] at hMn hMi
  set yP := (2 * ε * ‖q‖⁻¹) • (q + (z / 2) • perp q) with hyP
  set yM := (2 * ε * ‖q‖⁻¹) • (-q + (z / 2) • perp q) with hyM
  have hP := hgood yP (hsmall yP hPn.le)
  have hM := hgood yM (hsmall yM hMn.le)
  -- the rectangle `D = D^q_-[ε², με]`
  set D := lowerRect q (ε ^ 2) (μ * ε) with hD
  have hDsub : D ⊆ lowerRect q (μ * ε) (μ * ε) :=
    lowerRect_mono (by rw [sq]; exact mul_le_mul_of_nonneg_right hεμ.le hε.le) le_rfl
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1.le
  have hμ2 : μ ^ 2 ≤ 1 := pow_le_one₀ hμ.le hμ1.le
  have hDgood : ∀ d ∈ D, (x₀ + d ∈ U ∧ f x₀ / 2 < f (x₀ + d)) ∧ ψ x₀ - c * ε ^ 2 ≤ ψ (x₀ + d) ∧
      ((ψ (x₀ + d) : ℝ) : EReal) ≤ u (x₀ + d) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := lowerRect_bounds hq hd
    have e1 : (ε ^ 2) ^ 2 ≤ ε ^ 2 := by
      rw [sq (ε ^ 2)]; exact (mul_le_mul_of_nonneg_left hε2 (sq_nonneg ε)).trans_eq (mul_one _)
    have e2 : (μ * ε) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_right hμ2 (sq_nonneg ε)).trans_eq (one_mul _)
    have hd3 : ‖d‖ ^ 2 ≤ 2 * ε ^ 2 := by linarith
    have e3 : 0 ≤ ε ^ 2 * z ^ 2 := by positivity
    obtain ⟨hdU, hdψ, hdu⟩ := hgood d (hsmall d (by linarith [sq_nonneg ε]))
    refine ⟨hdU, ?_, hdu⟩
    rw [hξ, real_inner_smul_left, real_inner_comm] at hdψ
    rw [hc]
    linarith [mul_le_mul_of_nonneg_left hd1 hlam.le, mul_le_mul_of_nonneg_left hd3 hK.le]
  have hmin := h76 (x₀ + yM) hM.1.1 (x₀ + yP) hP.1.1 (ε ^ 2) (μ * ε) (by positivity) (by positivity)
    (by rintro _ ⟨d, hd, rfl⟩; exact (hDgood d hd).1)
    (by
      refine (Set.vadd_set_mono (hDsub.trans (hcone ε hε).1)).trans ?_
      rw [vadd_vadd])
    (by
      refine (Set.vadd_set_mono (hDsub.trans (hcone ε hε).2)).trans ?_
      rw [vadd_vadd])
  -- the three lower bounds
  have hlP : ((ψ x₀ : ℝ) : EReal) < u (x₀ + yP) := by
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) hP.2.2
    have h := hP.2.1
    rw [hξ, real_inner_smul_left, hPi, hPn] at h
    linarith [mul_lt_mul_of_pos_left hε3' hε]
  have hlM : ((ψ x₀ : ℝ) : EReal) < u (x₀ + yM) := by
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) hM.2.2
    have h := hM.2.1
    rw [hξ, real_inner_smul_left, hMi, hMn] at h
    linarith [mul_lt_mul_of_pos_left hε3' hε]
  have hs : (((ψ x₀ - c * ε ^ 2 : ℝ)) : EReal) ≤ ⨅ x ∈ x₀ +ᵥ D, u x := by
    refine le_iInf₂ fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := hx
    exact (EReal.coe_le_coe_iff.2 (hDgood d hd).2.1).trans (hDgood d hd).2.2
  have hgain : c * ε ^ 2 < g * Real.sqrt (2 * ε ^ 2 * (μ * ε)) := by
    have h1 : c * ε ^ 2 / g < Real.sqrt (2 * ε ^ 2 * (μ * ε)) := by
      rw [Real.lt_sqrt (by positivity), div_pow, div_lt_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_left hε4' (pow_pos hε 3)]
    exact (div_lt_iff₀' hg).1 h1
  have hlD : ((ψ x₀ : ℝ) : EReal) <
      (⨅ x ∈ x₀ +ᵥ D, u x) + ((g * Real.sqrt (2 * ε ^ 2 * (μ * ε)) : ℝ) : EReal) := by
    refine lt_of_lt_of_le ?_ (add_le_add hs le_rfl)
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  have hlt := lt_min (lt_min hlM hlP) hlD
  rw [← heq] at hmin
  exact absurd hmin (not_le.2 hlt)

end DualTwo

/-! ### The reduction -/

/-- **Lemma 7.2, attained form, from the steps and Lemma 7.6**:
`Lemma72GradientPartStep`, `Lemma72ConeStep`, `Lemma72TaylorStep` and `Lemma76ReducedPlanarGrowthStmt` give
`Lemma72DualTwoExistsStmt`. On the almost sure event of Lemma 7.6, assume `⟨ξ, v_p⟩⟨ξ, w_p⟩ < 0` for every `p ∈ 𝒩*`
(`ξ = Dψ(x₀) ≠ 0`); then `q = -φ(ξ^⊥)⁻¹ ξ^⊥ ∈ ℰ̃`, `ξ = φ(ξ^⊥) q^⊥`, and `DualTwo.lemma72_absurd` gives the
contradiction. -/
theorem lemma72Exists_of_steps (hG : Lemma72GradientPartStep) (hC : Lemma72ConeStep)
    (hT : Lemma72TaylorStep) (h76 : Lemma76ReducedPlanarGrowthStmt.{u}) :
    Lemma72DualTwoExistsStmt.{u} := by
  intro φ U f _hφ hU hUb hf Ω _ P _ X hX
  obtain ⟨ζ, hζ, ρ, hρ, h⟩ := h76 φ
  filter_upwards [h U f hU hUb hf Ω P X hX] with ω hω
  intro x₀ hx₀ ψ hψ htouch hξ
  by_contra hneg
  push Not at hneg
  have hq := hG φ _ hξ hneg
  set ξ := gradient ψ x₀ with hξdef
  set q := -(φ (perp ξ))⁻¹ • perp ξ with hqdef
  have hlam : 0 < φ (perp ξ) := φ.apply_pos (perp_ne_zero hξ)
  have hξq : ξ = φ (perp ξ) • perp q := by
    rw [hqdef, perp_smul, DualTwo.perp_perp_eq, smul_smul,
      show φ (perp ξ) * -(φ (perp ξ))⁻¹ = -1 by field_simp [hlam.ne'], neg_one_smul, neg_neg]
  exact DualTwo.lemma72_absurd hC hT hU hf hx₀ hψ htouch (φ.ne_zero_of_mem_offFacetExtremeSet hq)
    (hζ q hq) (hρ _ (hf.2.1 x₀ hx₀)) hlam hξq
    fun xMP hMP xPP hPP a b ha hb h1 h2 h3 => hω q hq xMP hMP x₀ hx₀ xPP hPP a b ha hb h1 h2 h3

/-- **Lemma 7.2 as printed** (`Lemma72DualTwoStmt`) from the
attained form: a `p ∈ 𝒩*` with `⟨ξ, v_p⟩⟨ξ, w_p⟩ ≥ 0` bounds the `EReal` supremum from below by `0`. -/
theorem lemma72_of_exists (h : Lemma72DualTwoExistsStmt.{u}) : Lemma72DualTwoStmt.{u} := by
  intro φ U f hφ hU hUb hf Ω _ P _ X hX
  filter_upwards [h φ U f hφ hU hUb hf Ω P X hX] with ω hω
  intro x₀ hx₀ ψ hψ htouch hξ
  obtain ⟨p, hp, hp0⟩ := hω x₀ hx₀ ψ hψ htouch hξ
  exact le_iSup₂_of_le p hp (EReal.coe_nonneg.2 hp0)

namespace PlanarNorm

/-- The remark of the paper: for a polyhedral norm (Definition 2.1(ii),
`ℝ² = ⋃_{p ∈ 𝒩*} 𝒬_p`) the set `ℰ̃` is empty, so Lemma 7.2 needs no growth argument there. -/
theorem offFacetExtremeSet_eq_empty_of_isPolyhedral {φ : PlanarNorm} (h : φ.IsPolyhedral) :
    φ.offFacetExtremeSet = ∅ := by
  rw [offFacetExtremeSet, h.2]
  simp

end PlanarNorm

end ParetoPeeling
