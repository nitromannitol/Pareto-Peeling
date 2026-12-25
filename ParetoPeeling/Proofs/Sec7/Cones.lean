import ParetoPeeling.Steps.Sec7.Prop76
import ParetoPeeling.Steps.Sec7.Lemma78
import ParetoPeeling.Steps.Sec7.Lemma79

/-! # Propositions 7.4-7.6 and Lemmas 7.8-7.9: manipulations of cones

Proofs of the steps stated in `ParetoPeeling.Steps.Sec7.Prop74`, `Prop75`, `Prop76`, `Lemma78`, `Lemma79`, and the
resulting statements of the paper, Sections 7.7-7.8:

* `prop74 : Prop74BasicGeneralityStmt` (Proposition 7.4, `P: basic generality`);
* `prop75 : Prop75EpsilonChoiceStmt` (Proposition 7.5, `prop:epsilon-choice`);
* `prop76 : Prop76ConvexityStmt` (Proposition 7.6, `P: convexity thing`);
* `lemma78 : Lemma78LimitingDirectionStmt` (Lemma 7.8, `lemma:limiting-direction-part`);
* `lemma79 : Lemma79ConvexThingStmt` (Lemma 7.9, `lemma:convex-thing`).

All five are unconditional. Proposition 7.5 uses the finiteness of `𝒩*(δ)` (`prop25WideFiniteStep`, proved in
`ParetoPeeling.Proofs.Sec2.LocalBoundedness`).
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-! ### Proposition 7.4 -/

/-- `N(q)` has at most one element. -/
theorem prop74SubsingletonStep : Prop74SubsingletonStep := by
  intro φ q p hp p' hp'
  by_contra h
  exact Set.disjoint_left.mp (PlanarNorm.disjoint_interior_facetCone (φ := φ) h) hp.2 hp'.2

/-- For `q ∈ ℰ̃`, `⟨v_p, q^⊥⟩ ⟨-w_p, q^⊥⟩ ≥ 0`. -/
theorem prop74PerpSignStep : Prop74PerpSignStep := by
  intro φ q hq p hp
  obtain ⟨h1, h2⟩ := φ.notMem_facetCone_of_mem_offFacetExtremeSet hq hp
  rw [inner_neg_left]
  rcases φ.inner_perp_signs_of_notMem hp h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith

/-- If `{p, -p} ∩ N(q) = ∅`, then `⟨v_p, q⟩ ⟨-w_p, q⟩ ≥ 0`. -/
theorem prop74AxisSignStep : Prop74AxisSignStep := by
  intro φ q p hp hN
  have hp' : -p ∈ φ.cornerSet := PlanarNorm.neg_mem_cornerSet_iff.mpr hp
  have h1 : perp q ∉ interior (φ.facetCone p) := fun h =>
    (Set.eq_empty_iff_forall_notMem.mp hN) p ⟨Or.inl rfl, hp, h⟩
  have h2 : -perp q ∉ interior (φ.facetCone p) := fun h => by
    refine (Set.eq_empty_iff_forall_notMem.mp hN) (-p) ⟨Or.inr rfl, hp', ?_⟩
    rw [PlanarNorm.facetCone_neg, interior_neg_plane, Set.mem_neg]
    exact h
  have k1 : ¬ (0 < ⟪φ.flatV p, q⟫_ℝ ∧ 0 < ⟪φ.flatW p, q⟫_ℝ) := fun ⟨a, b⟩ =>
    h1 (φ.mem_interior_facetCone_of_cross_pos hp (by rwa [cross_perp_right])
      (by rwa [cross_perp_right]))
  have k2 : ¬ (⟪φ.flatV p, q⟫_ℝ < 0 ∧ ⟪φ.flatW p, q⟫_ℝ < 0) := fun ⟨a, b⟩ =>
    h2 (φ.mem_interior_facetCone_of_cross_pos hp (by rw [cross_neg_right, cross_perp_right]; linarith)
      (by rw [cross_neg_right, cross_perp_right]; linarith))
  rw [inner_neg_left]
  by_contra h
  push Not at h
  rcases lt_trichotomy ⟪φ.flatV p, q⟫_ℝ 0 with ha | ha | ha
  · exact k2 ⟨ha, by nlinarith⟩
  · rw [ha, zero_mul] at h
    exact lt_irrefl _ h
  · exact k1 ⟨ha, by nlinarith⟩

/-- The two sign conditions put `𝒬_p = cone{v_p, -w_p}` in a quadrant.
-/
theorem prop74QuadrantStep : Prop74QuadrantStep := by
  intro φ q p hp hA hP
  have key : ∀ x ∈ φ.facetCone p, ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ u : Plane,
      ⟪x, u⟫_ℝ = c * ⟪φ.flatV p, u⟫_ℝ + d * ⟪-φ.flatW p, u⟫_ℝ := by
    intro x hx
    obtain ⟨c, d, hc, hd, rfl⟩ := φ.exists_eq_of_mem_facetCone hp hx
    exact ⟨c, d, hc, hd, fun u => by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left]; ring⟩
  rcases mul_nonneg_iff.mp hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases mul_nonneg_iff.mp hP with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · left
    intro x hx
    obtain ⟨c, d, hc, hd, h⟩ := key x hx
    exact ⟨by rw [h q]; nlinarith, by rw [h (perp q)]; nlinarith⟩
  · right; right; left
    intro x hx
    obtain ⟨c, d, hc, hd, h⟩ := key x hx
    exact ⟨by rw [h q]; nlinarith, by rw [h (perp q)]; nlinarith⟩
  · right; left
    intro x hx
    obtain ⟨c, d, hc, hd, h⟩ := key x hx
    exact ⟨by rw [h q]; nlinarith, by rw [h (perp q)]; nlinarith⟩
  · right; right; right
    intro x hx
    obtain ⟨c, d, hc, hd, h⟩ := key x hx
    exact ⟨by rw [h q]; nlinarith, by rw [h (perp q)]; nlinarith⟩

/-- **Proposition 7.4** (`P: basic generality`). -/
theorem prop74 : Prop74BasicGeneralityStmt :=
  prop74_of_steps prop74SubsingletonStep prop74PerpSignStep prop74AxisSignStep prop74QuadrantStep

/-! ### Proposition 7.5 -/

/-- For `q ∈ ℰ̃`, `𝒬_{p'} ⊆ {⟨·, q^⊥⟩ ≥ 0}` for `p' ∈ N(q')`, `q' ∈ B(q, |q|) ∩ {φ = 1}`:
`q'^⊥ ∈ 𝒬_{p'}` has `⟨q'^⊥, q^⊥⟩ = ⟨q', q⟩ > 0`, and the
extreme rays `v_{p'}`, `-w_{p'}` lie on the same side of `ℝ q` since `±q ∉ 𝒬_{p'}`. -/
theorem prop75UpperHalfStep : Prop75UpperHalfStep := by
  intro φ q hq
  have hq0 := φ.ne_zero_of_mem_offFacetExtremeSet hq
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨‖q‖, hn, fun q' hq' p' hp' => ?_⟩
  have hp := hp'.1
  obtain ⟨h1, h2⟩ := φ.notMem_facetCone_of_mem_offFacetExtremeSet hq hp
  have hpos : 0 < ⟪perp q', perp q⟫_ℝ := by
    rw [inner_perp_perp]
    have hd : ‖q' - q‖ < ‖q‖ := by rw [← dist_eq_norm]; exact hq'.1
    obtain ⟨l1, -⟩ := abs_le.mp (abs_real_inner_le_norm (q' - q) q)
    have h4 : ⟪q', q⟫_ℝ = ⟪q' - q, q⟫_ℝ + ‖q‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    nlinarith [mul_lt_mul_of_pos_right hd hn]
  obtain ⟨c, d, hc, hd, hu⟩ := φ.exists_eq_of_mem_facetCone hp (interior_subset hp'.2)
  intro x hx
  obtain ⟨c', d', hc', hd', rfl⟩ := φ.exists_eq_of_mem_facetCone hp hx
  show 0 ≤ ⟪c' • φ.flatV p' - d' • φ.flatW p', perp q⟫_ℝ
  rw [hu, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hpos
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  rcases φ.inner_perp_signs_of_notMem hp h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · nlinarith
  · nlinarith

/-- For `q ∈ ℰ̃`, `q' ∈ B(q, |q|/4) ∩ {φ = 1}`, `p' ∈ N(q')` and `0 ≠ v ∈ 𝒬_{p'} ∩ Ā_{1/2}(q)`, the unit vectors
`v / |v|` and `q'^⊥ / |q'^⊥|` of `𝒬_{p'}` have cross product of absolute value `> 1/4`. -/
theorem prop75WideStep : Prop75WideStep := by
  intro φ q hq
  have hq0 := φ.ne_zero_of_mem_offFacetExtremeSet hq
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine ⟨‖q‖ / 4, by positivity, 1 / 2, by norm_num, fun q' hq' p' hp' v hv hv0 => ?_⟩
  have hq'0 : q' ≠ 0 := by
    rintro rfl
    have h1 : φ 0 = 1 := hq'.2
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hnq' : 0 < ‖q'‖ := norm_pos_iff.mpr hq'0
  have hcl : |⟪v, perp q⟫_ℝ| ≤ 1 / 2 * |⟪v, q⟫_ℝ| := closure_conicNbhd_subset _ _ hv.2
  have hd : ‖q' - q‖ < ‖q‖ / 4 := by rw [← dist_eq_norm]; exact hq'.1
  have hkey : 1 / 4 * (‖v‖ * ‖q'‖) < |⟪v, q'⟫_ℝ| := by
    have e1 := norm_mul_norm_le_abs_add_abs v q
    obtain ⟨l1, l2⟩ := abs_le.mp (abs_real_inner_le_norm v (q' - q))
    have e3 : ⟪v, q'⟫_ℝ = ⟪v, q⟫_ℝ + ⟪v, q' - q⟫_ℝ := by rw [inner_sub_right]; ring
    have e4 : |⟪v, q⟫_ℝ| - ‖v‖ * ‖q' - q‖ ≤ |⟪v, q'⟫_ℝ| := by
      obtain ⟨m1, m2⟩ := abs_le.mp (le_refl |⟪v, q'⟫_ℝ|)
      rcases le_total 0 ⟪v, q⟫_ℝ with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
    have e5 : ‖q'‖ ≤ ‖q‖ + ‖q' - q‖ := by
      calc ‖q'‖ = ‖q + (q' - q)‖ := by congr 1; abel
        _ ≤ ‖q‖ + ‖q' - q‖ := norm_add_le _ _
    have e6 : ‖v‖ * ‖q'‖ ≤ ‖v‖ * ‖q‖ + ‖v‖ * ‖q' - q‖ := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left e5 hnv.le
    have e7 : ‖v‖ * ‖q' - q‖ < ‖v‖ * (‖q‖ / 4) := mul_lt_mul_of_pos_left hd hnv
    have e8 : 0 < ‖v‖ * ‖q‖ := mul_pos hnv hn
    linarith
  refine ⟨hp'.1, ‖v‖⁻¹ • v, PlanarNorm.smul_mem_facetCone (inv_nonneg.mpr hnv.le) hv.1,
    ‖q'‖⁻¹ • perp q', PlanarNorm.smul_mem_facetCone (inv_nonneg.mpr hnq'.le) (interior_subset hp'.2),
    ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  · rw [norm_smul, norm_inv, norm_norm, norm_perp, inv_mul_cancel₀ hnq'.ne']
  · rw [cross_smul_left, cross_smul_right, cross_perp_right, abs_mul, abs_mul, abs_inv, abs_inv,
      abs_norm, abs_norm, ← mul_assoc, ← mul_inv, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    exact hkey

/-- Real arithmetic behind `prop75FixedConeStep`: if `a`, `-b` have the same strict sign, `ζ |A| < |a|`,
`ζ |B| < |b|`, `c, d ≥ 0` and `|c a - d b| ≤ ζ |c A - d B|`, then `c = d = 0`. -/
lemma eq_zero_of_abs_le_of_signs {a b A B c d ζ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hζ : 0 ≤ ζ)
    (hab : 0 < a ∧ b < 0 ∨ a < 0 ∧ 0 < b) (hA : ζ * |A| < |a|) (hB : ζ * |B| < |b|)
    (h : |c * a - d * b| ≤ ζ * |c * A - d * B|) : c = 0 ∧ d = 0 := by
  obtain ⟨m1, m2⟩ := abs_le.mp (le_refl |c * a - d * b|)
  have h1 : c * |a| + d * |b| ≤ |c * a - d * b| := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_pos ha, abs_of_neg hb]; linarith
    · rw [abs_of_neg ha, abs_of_pos hb]; linarith
  have h2 : |c * A - d * B| ≤ c * |A| + d * |B| := by
    obtain ⟨n1, n2⟩ := abs_le.mp (le_refl |A|)
    obtain ⟨n3, n4⟩ := abs_le.mp (le_refl |B|)
    refine abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h3 := mul_le_mul_of_nonneg_left h2 hζ
  have k1 := mul_nonneg hc (sub_pos.mpr hA).le
  have k2 := mul_nonneg hd (sub_pos.mpr hB).le
  have hc0 : c * (|a| - ζ * |A|) = 0 := by nlinarith
  have hd0 : d * (|b| - ζ * |B|) = 0 := by nlinarith
  exact ⟨(mul_eq_zero.mp hc0).resolve_right (sub_pos.mpr hA).ne',
    (mul_eq_zero.mp hd0).resolve_right (sub_pos.mpr hB).ne'⟩

/-- For `q ∈ ℰ̃` and `p ∈ 𝒩*`, `𝒬_p ∩ Ā_ζ(q) ⊆ {0}` for
`ζ = min(|⟨v_p, q^⊥⟩|, |⟨w_p, q^⊥⟩|) / (|⟨v_p, q⟩| + |⟨w_p, q⟩| + 1)` (compare the explicit `ζ(q)` of Case (i)). -/
theorem prop75FixedConeStep : Prop75FixedConeStep := by
  intro φ q hq p hp
  obtain ⟨h1, h2⟩ := φ.notMem_facetCone_of_mem_offFacetExtremeSet hq hp
  have hab := φ.inner_perp_signs_of_notMem hp h1 h2
  have ha : ⟪φ.flatV p, perp q⟫_ℝ ≠ 0 := by
    rcases hab with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ne'
    · exact h.ne
  have hb : ⟪φ.flatW p, perp q⟫_ℝ ≠ 0 := by
    rcases hab with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.ne
    · exact h.ne'
  have hm : 0 < min |⟪φ.flatV p, perp q⟫_ℝ| |⟪φ.flatW p, perp q⟫_ℝ| :=
    lt_min (abs_pos.mpr ha) (abs_pos.mpr hb)
  have hS : 0 < |⟪φ.flatV p, q⟫_ℝ| + |⟪φ.flatW p, q⟫_ℝ| + 1 := by positivity
  have hmA := min_le_left |⟪φ.flatV p, perp q⟫_ℝ| |⟪φ.flatW p, perp q⟫_ℝ|
  have hmB := min_le_right |⟪φ.flatV p, perp q⟫_ℝ| |⟪φ.flatW p, perp q⟫_ℝ|
  have nA := abs_nonneg ⟪φ.flatV p, q⟫_ℝ
  have nB := abs_nonneg ⟪φ.flatW p, q⟫_ℝ
  refine ⟨min |⟪φ.flatV p, perp q⟫_ℝ| |⟪φ.flatW p, perp q⟫_ℝ| /
    (|⟪φ.flatV p, q⟫_ℝ| + |⟪φ.flatW p, q⟫_ℝ| + 1), div_pos hm hS, fun x hx => ?_⟩
  have hζA : min |⟪φ.flatV p, perp q⟫_ℝ| |⟪φ.flatW p, perp q⟫_ℝ| /
      (|⟪φ.flatV p, q⟫_ℝ| + |⟪φ.flatW p, q⟫_ℝ| + 1) * |⟪φ.flatV p, q⟫_ℝ| < |⟪φ.flatV p, perp q⟫_ℝ| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hS]
    nlinarith [mul_le_mul_of_nonneg_right hmA nA, mul_nonneg (abs_nonneg ⟪φ.flatV p, perp q⟫_ℝ) nB]
  have hζB : min |⟪φ.flatV p, perp q⟫_ℝ| |⟪φ.flatW p, perp q⟫_ℝ| /
      (|⟪φ.flatV p, q⟫_ℝ| + |⟪φ.flatW p, q⟫_ℝ| + 1) * |⟪φ.flatW p, q⟫_ℝ| < |⟪φ.flatW p, perp q⟫_ℝ| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hS]
    nlinarith [mul_le_mul_of_nonneg_right hmB nB, mul_nonneg (abs_nonneg ⟪φ.flatW p, perp q⟫_ℝ) nA]
  rw [Set.mem_singleton_iff]
  obtain ⟨c, d, hc, hd, rfl⟩ := φ.exists_eq_of_mem_facetCone hp hx.1
  have hcl := closure_conicNbhd_subset _ _ hx.2
  simp only [Set.mem_setOf_eq, inner_sub_left, real_inner_smul_left] at hcl
  obtain ⟨rfl, rfl⟩ := eq_zero_of_abs_le_of_signs hc hd (div_pos hm hS).le hab hζA hζB hcl
  simp

/-- **Proposition 7.5** (`prop:epsilon-choice`). -/
theorem prop75 : Prop75EpsilonChoiceStmt :=
  prop75_of_steps prop75UpperHalfStep prop75WideStep prop75FixedConeStep prop25WideFiniteStep

/-! ### Proposition 7.6 -/

/-- Under the hypotheses of Proposition 7.6, `v_p` and `-w_p` lie strictly above `Ā_ζ(q)`. -/
theorem prop76ExtremeRayStep : Prop76ExtremeRayStep := by
  intro φ q hq p hp ζ hζ hU hA
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact zero_ne_one hq
  have hbasis := PlanarNorm.isFlatConeBasis_flatW_flatV hp
  have key : ∀ x ∈ φ.facetCone p, x ≠ 0 → ζ * |⟪x, q⟫_ℝ| < ⟪x, perp q⟫_ℝ := by
    intro x hx hx0
    have hβ : 0 ≤ ⟪x, perp q⟫_ℝ := hU hx
    have hnot : x ∉ closure (conicNbhd ζ q) := fun h => hx0 (by
      have hx' : x ∈ φ.facetCone p ∩ closure (conicNbhd ζ q) := ⟨hx, h⟩
      rw [hA] at hx'
      exact hx')
    rw [closure_conicNbhd hζ hq0] at hnot
    simp only [Set.mem_setOf_eq, not_le] at hnot
    rwa [abs_of_nonneg hβ] at hnot
  have hv0 : φ.flatV p ≠ 0 := by
    intro h
    have h1 := hbasis.2.1
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hw0 : -φ.flatW p ≠ 0 := by
    intro h
    have h1 := hbasis.1
    rw [neg_eq_zero.mp h, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨key _ hbasis.v_mem hv0, ?_⟩
  have h := key _ hbasis.neg_w_mem hw0
  rwa [inner_neg_left, inner_neg_left, abs_neg] at h

/-- If `v_p`, `-w_p` lie strictly above `Ā_ζ(q)`, then `A_ζ(q) ∩ {⟨·, q⟩ ≥ 0} ⊆ Q_p`:
Lagrange's identity gives `v_p × x ≤ 0 ≤ w_p × x`. -/
theorem prop76SectorStep : Prop76SectorStep := by
  intro φ q hq0 p hp ζ hv hw x hx
  have hxq : 0 ≤ ⟪x, q⟫_ℝ := hx.2
  have hxA : |⟪x, perp q⟫_ℝ| < ζ * |⟪x, q⟫_ℝ| := hx.1
  rw [abs_of_nonneg hxq] at hxA
  have hqq : 0 < ⟪q, q⟫_ℝ := real_inner_self_pos.mpr hq0
  have L1 := inner_mul_inner_perp_sub (φ.flatV p) x q
  have L2 := inner_mul_inner_perp_sub (φ.flatW p) x q
  have a1 : ⟪φ.flatV p, q⟫_ℝ * ⟪x, perp q⟫_ℝ ≤ |⟪φ.flatV p, q⟫_ℝ| * |⟪x, perp q⟫_ℝ| := by
    rw [← abs_mul]; exact le_abs_self _
  have a2 : -(|⟪φ.flatW p, q⟫_ℝ| * |⟪x, perp q⟫_ℝ|) ≤ ⟪φ.flatW p, q⟫_ℝ * ⟪x, perp q⟫_ℝ := by
    rw [← abs_mul]; exact (abs_le.mp (le_refl _)).1
  have b1 := mul_le_mul_of_nonneg_left hxA.le (abs_nonneg ⟪φ.flatV p, q⟫_ℝ)
  have b2 := mul_le_mul_of_nonneg_left hxA.le (abs_nonneg ⟪φ.flatW p, q⟫_ℝ)
  have c1 := mul_le_mul_of_nonneg_right hv.le hxq
  have c2 := mul_le_mul_of_nonneg_right hw.le hxq
  rw [PlanarNorm.flatCone_eq_setOf_cross hp]
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_pos hqq h]
  · by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hqq h]

/-- `A_ζ(q)` is symmetric. -/
theorem prop76SymmetryStep : Prop76SymmetryStep := by
  rintro ζ q x ⟨hx, hxq⟩
  rw [Set.mem_neg]
  refine ⟨?_, ?_⟩
  · show |⟪-x, perp q⟫_ℝ| < ζ * |⟪-x, q⟫_ℝ|
    rw [inner_neg_left, inner_neg_left, abs_neg, abs_neg]
    exact hx
  · show 0 ≤ ⟪-x, q⟫_ℝ
    rw [inner_neg_left]
    exact neg_nonneg.mpr hxq

/-- **Proposition 7.6** (`P: convexity thing`); the paper
gives only a "proof by picture". -/
theorem prop76 : Prop76ConvexityStmt :=
  prop76_of_steps prop76ExtremeRayStep prop76SectorStep prop76SymmetryStep

/-! ### Lemma 7.8 -/

/-- For `v ∈ A_ζ(q)` and `|q' - q| < |q| / (1 + ζ)`, `⟨v, q'⟩` has the strict sign of `⟨v, q⟩`. -/
theorem lemma78SignStep : Lemma78SignStep := by
  intro q hq0 ζ hζ q' hq' v hv
  have hv : |⟪v, perp q⟫_ℝ| < ζ * |⟪v, q⟫_ℝ| := hv
  have h1ζ : 0 < 1 + ζ := by linarith
  have hd : ‖q' - q‖ * (1 + ζ) < ‖q‖ := by
    have h : dist q' q < ‖q‖ / (1 + ζ) := hq'
    rwa [dist_eq_norm, lt_div_iff₀ h1ζ] at h
  have e1 := norm_mul_norm_le_abs_add_abs v q
  obtain ⟨l1, l2⟩ := abs_le.mp (abs_real_inner_le_norm v (q' - q))
  have e3 : ⟪v, q'⟫_ℝ = ⟪v, q⟫_ℝ + ⟪v, q' - q⟫_ℝ := by rw [inner_sub_right]; ring
  have hα : 0 < |⟪v, q⟫_ℝ| := by
    rcases (abs_nonneg ⟪v, q⟫_ℝ).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hv
      exact absurd hv (not_lt.mpr (abs_nonneg _))
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; simp at hα)
  have h5 := mul_lt_mul_of_pos_left hd hvn
  have key : ‖v‖ * ‖q' - q‖ < |⟪v, q⟫_ℝ| := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h h1ζ.le]
  constructor
  · intro h
    rw [abs_of_neg h] at key
    rw [e3]
    linarith
  · intro h
    rw [abs_of_pos h] at key
    rw [e3]
    linarith

/-- **Lemma 7.8** (`lemma:limiting-direction-part`). -/
theorem lemma78 : Lemma78LimitingDirectionStmt :=
  lemma78_of_steps lemma78SignStep

/-! ### Lemma 7.9 -/

/-- **Lemma 7.9** (`lemma:convex-thing`). -/
theorem lemma79 : Lemma79ConvexThingStmt :=
  lemma79ConvexThing

end ParetoPeeling
