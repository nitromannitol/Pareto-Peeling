import ParetoPeeling.Defs.Norm
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Norm geometry of Section 2.1

The facts of Section 2.1 ("Geometric Preliminaries") about a
norm `φ : PlanarNorm` on `ℝ²`, its dual norm `φ*`, the corner set `𝒩*`, the facet cones `𝒬_p` and the flat
cones `Q_p`.

* `PlanarNorm.exists_dualNorm_eq`: the supremum defining `φ*(p)` is attained (the `max`);
* `PlanarNorm.exists_dualNorm_le_one_inner_eq`: Hahn-Banach, `φ(q) = max {⟨r, q⟩ | φ*(r) ≤ 1}`;
* `PlanarNorm.subdiff_dualNorm_eq`: `∂φ*(p) = {q | φ(q) = 1, ⟨p, q⟩ = 1}` when `φ*(p) = 1`;
* `PlanarNorm.facetCone_eq_coneOf_subdiff`: `𝒬_p = cone(∂φ*(p))`;
* `PlanarNorm.isFlatConeBasis_flatW_flatV`: for `p ∈ 𝒩*`, `{w_p, v_p}` is a basis as in
  eq. `eq:normball-facets`;
* `PlanarNorm.hasBoundaryFacet_iff_cornerSet_nonempty`: eq. `eq:facets_characterize`;
* `PlanarNorm.neg_mem_cornerSet_iff`, `PlanarNorm.facetCone_neg`, `PlanarNorm.flatCone_neg`:
  eq. `eq:negation-thing`;
* `PlanarNorm.interior_facetCone_nonempty`, `PlanarNorm.pairwiseDisjoint_interior_facetCone`,
  `PlanarNorm.countable_cornerSet`.

Also: uniqueness of the basis (`PlanarNorm.IsFlatConeBasis.unique`), `w_{-p} = -w_p`, `v_{-p} = -v_p`
(`PlanarNorm.flatW_neg_and_flatV_neg`), and the descriptions `𝒬_p = {v_p × x ≥ 0, w_p × x ≥ 0}`,
`Q_p = {v_p × x ≤ 0, w_p × x ≥ 0}` (`PlanarNorm.facetCone_eq_setOf_cross`, `PlanarNorm.flatCone_eq_setOf_cross`).
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-! ### Coordinates in the plane -/

lemma inner_eq_coord (x y : Plane) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

lemma plane_ext_iff {x y : Plane} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ => ?_⟩
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma norm_sq_eq_coord (x : Plane) : ‖x‖ ^ 2 = x 0 * x 0 + x 1 * x 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]

@[simp] lemma perp_zero_coord (p : Plane) : perp p 0 = -p 1 := rfl
@[simp] lemma perp_one_coord (p : Plane) : perp p 1 = p 0 := rfl

lemma pt_one_zero_ne_zero : pt 1 0 ≠ 0 := by
  intro h
  have := congrArg (fun x : Plane => x 0) h
  simp at this

lemma cross_neg_left (x y : Plane) : cross (-x) y = -cross x y := by
  simp [cross]; ring

lemma cross_smul_left (c : ℝ) (x y : Plane) : cross (c • x) y = c * cross x y := by
  simp [cross]; ring

lemma cross_smul_right (c : ℝ) (x y : Plane) : cross x (c • y) = c * cross x y := by
  simp [cross]; ring

lemma cross_comm (x y : Plane) : cross y x = -cross x y := by
  simp [cross]; ring

lemma cross_neg_right (x y : Plane) : cross x (-y) = -cross x y := by
  simp [cross]; ring

lemma cross_eq_inner_perp (x y : Plane) : cross x y = ⟪perp x, y⟫_ℝ := by
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord, cross]; ring

lemma continuous_cross_right (x : Plane) : Continuous fun y : Plane => cross x y := by
  simp only [cross_eq_inner_perp]; exact continuous_const.inner continuous_id

/-- Lagrange's identity in the frame `{p, perp p}`:
`⟨a, p⟩⟨b, p^⊥⟩ - ⟨a, p^⊥⟩⟨b, p⟩ = |p|² (a × b)`. -/
lemma inner_mul_inner_perp_sub (a b p : Plane) :
    ⟪a, p⟫_ℝ * ⟪b, perp p⟫_ℝ - ⟪a, perp p⟫_ℝ * ⟪b, p⟫_ℝ = ⟪p, p⟫_ℝ * cross a b := by
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord, cross]; ring

/-- A vector is determined by its components along `p ≠ 0` and `perp p`. -/
lemma eq_of_inner_eq_of_inner_perp_eq {p x y : Plane} (hp : p ≠ 0) (h1 : ⟪x, p⟫_ℝ = ⟪y, p⟫_ℝ)
    (h2 : ⟪x, perp p⟫_ℝ = ⟪y, perp p⟫_ℝ) : x = y := by
  have hn : p 0 * p 0 + p 1 * p 1 ≠ 0 := by
    rw [← norm_sq_eq_coord]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord] at h1 h2
  rw [plane_ext_iff]
  constructor
  · apply mul_right_cancel₀ hn; linear_combination p 0 * h1 - p 1 * h2
  · apply mul_right_cancel₀ hn; linear_combination p 1 * h1 + p 0 * h2

/-- The decomposition `(w × v) x = (w × x) v - (v × x) w` of a vector in the frame `{v, w}`. -/
lemma cross_smul_eq (w v x : Plane) : cross w v • x = cross w x • v - cross v x • w := by
  rw [plane_ext_iff]; simp [cross]; constructor <;> ring

/-- Two unit vectors with vanishing cross product are equal or opposite. -/
lemma eq_or_eq_neg_of_cross_eq_zero {u u' : Plane} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (h : cross u u' = 0) : u' = u ∨ u' = -u := by
  have hn : u 0 * u 0 + u 1 * u 1 = 1 := by rw [← norm_sq_eq_coord, hu]; norm_num
  have hc : u 0 * u' 1 - u 1 * u' 0 = 0 := h
  set t := ⟪u, u'⟫_ℝ with ht
  have key : u' = t • u := by
    rw [plane_ext_iff, ht, inner_eq_coord]
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor
    · linear_combination (-u' 0) * hn - u 1 * hc
    · linear_combination (-u' 1) * hn + u 0 * hc
  have habs : |t| = 1 := by
    rw [key, norm_smul, hu, mul_one, Real.norm_eq_abs] at hu'; exact hu'
  rcases (abs_eq zero_le_one).mp habs with h1 | h1
  · left; rw [key, h1, one_smul]
  · right; rw [key, h1, neg_one_smul]

namespace PlanarNorm

variable {φ : PlanarNorm}

/-! ### The dual norm -/

lemma apply_inv_smul_self {x : Plane} (hx : x ≠ 0) : φ ((φ x)⁻¹ • x) = 1 := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (φ.apply_pos hx),
    inv_mul_cancel₀ (φ.apply_pos hx).ne']

lemma dualNorm_le_of_forall {p : Plane} {C : ℝ} (h : ∀ q, ⟪p, q⟫_ℝ ≤ C * φ q) :
    φ.dualNorm p ≤ C := by
  refine csSup_le ⟨_, pt 1 0, pt_one_zero_ne_zero, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [div_le_iff₀ (φ.apply_pos hq)]
  exact h q

lemma dualNorm_nonneg (p : Plane) : 0 ≤ φ.dualNorm p := by
  have h1 := φ.div_le_dualNorm p pt_one_zero_ne_zero
  have h2 := φ.div_le_dualNorm p (neg_ne_zero.mpr pt_one_zero_ne_zero)
  rw [inner_neg_right, map_neg_eq_map, neg_div] at h2
  linarith

@[simp] lemma dualNorm_zero : φ.dualNorm 0 = 0 :=
  le_antisymm (dualNorm_le_of_forall fun q => by simp) (dualNorm_nonneg 0)

lemma dualNorm_neg (p : Plane) : φ.dualNorm (-p) = φ.dualNorm p := by
  have key : ∀ p : Plane, φ.dualNorm (-p) ≤ φ.dualNorm p := fun p =>
    dualNorm_le_of_forall fun q => by
      have := φ.inner_le_dualNorm_mul p (-q)
      rw [inner_neg_right, map_neg_eq_map] at this
      rw [inner_neg_left]; exact this
  exact le_antisymm (key p) (by simpa using key (-p))

lemma ne_zero_of_dualNorm_eq_one {p : Plane} (hp : φ.dualNorm p = 1) : p ≠ 0 := by
  rintro rfl; simp at hp

/-- The unit sphere `{φ = 1}` is compact. -/
lemma isCompact_unitSphere : IsCompact {q : Plane | φ q = 1} := by
  obtain ⟨c, hc, h⟩ := φ.exists_pos_mul_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq φ.continuous continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1 / c, fun q hq => ?_⟩
  have hq' : φ q = 1 := hq
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc]
  have := h q
  linarith [mul_comm c ‖q‖]

/-- The supremum defining `φ*(p)` is a maximum, attained on `{φ = 1}`.
-/
theorem exists_dualNorm_eq (p : Plane) : ∃ q, φ q = 1 ∧ ⟪p, q⟫_ℝ = φ.dualNorm p := by
  obtain ⟨q₀, hq₀, hmax⟩ := φ.isCompact_unitSphere.exists_isMaxOn
    ⟨_, φ.apply_inv_smul_self pt_one_zero_ne_zero⟩
    (continuous_const.inner continuous_id : Continuous fun q : Plane => ⟪p, q⟫_ℝ).continuousOn
  have hq₀' : φ q₀ = 1 := hq₀
  have hne : q₀ ≠ 0 := by rintro rfl; simp at hq₀'
  refine ⟨q₀, hq₀', le_antisymm ?_ ?_⟩
  · simpa [hq₀'] using φ.div_le_dualNorm p hne
  · refine dualNorm_le_of_forall fun q => ?_
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    have := isMaxOn_iff.mp hmax _ (φ.apply_inv_smul_self hq)
    rw [inner_smul_right, inv_mul_le_iff₀ (φ.apply_pos hq)] at this
    linarith [mul_comm (φ q) ⟪p, q₀⟫_ℝ]

/-- Hahn-Banach: `φ(q) = max {⟨r, q⟩ | φ*(r) ≤ 1}`, i.e. there is `r` with `φ*(r) ≤ 1` and `⟨r, q⟩ = φ(q)`
(`φ` is the dual norm of `φ*`). -/
theorem exists_dualNorm_le_one_inner_eq (q : Plane) :
    ∃ r, φ.dualNorm r ≤ 1 ∧ ⟪r, q⟫_ℝ = φ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨g, hgf, hg⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton (σ := RingHom.id ℝ) q (φ q) hq) (fun x => φ x)
    (fun c hc x => by
      show φ (c • x) = c * φ x
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc])
    (fun x y => map_add_le_add _ _ _)
    (by
      rintro ⟨x, hx⟩
      rw [LinearPMap.domain_mkSpanSingleton] at hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      show _ ≤ φ (a • q)
      rw [LinearPMap.mkSpanSingleton'_apply, map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self a) (apply_nonneg _ _))
  set r : Plane := (InnerProductSpace.toDual ℝ Plane).symm (LinearMap.toContinuousLinearMap g)
  have hr : ∀ x, ⟪r, x⟫_ℝ = g x := fun x => by
    simp [r, InnerProductSpace.toDual_symm_apply]
  refine ⟨r, dualNorm_le_of_forall fun x => by rw [hr, one_mul]; exact hg x, ?_⟩
  rw [hr]
  have := hgf ⟨q, Submodule.mem_span_singleton_self q⟩
  simp only at this
  rw [this, LinearPMap.mkSpanSingleton_apply]

/-- The subdifferential of `φ*` at a point of `{φ* = 1}`: `∂φ*(p) = {q | φ(q) = 1, ⟨p, q⟩ = 1}`
(these are the facets of `{φ = 1}`). -/
theorem subdiff_dualNorm_eq {p : Plane} (hp : φ.dualNorm p = 1) :
    subdiff φ.dualNorm p = {q | φ q = 1 ∧ ⟪p, q⟫_ℝ = 1} := by
  ext q
  constructor
  · intro hq
    have hq' : ∀ r, φ.dualNorm p + ⟪q, r - p⟫_ℝ ≤ φ.dualNorm r := hq
    have h0 := hq' 0
    have h2 := hq' ((2 : ℝ) • p)
    have h2' : φ.dualNorm ((2 : ℝ) • p) ≤ 2 := dualNorm_le_of_forall fun x => by
      rw [inner_smul_left]
      have := φ.inner_le_dualNorm_mul p x
      rw [hp, one_mul] at this
      simp only [RCLike.conj_to_real]; linarith
    rw [hp, dualNorm_zero, zero_sub, inner_neg_right] at h0
    have e : (2 : ℝ) • p - p = p := by rw [two_smul]; abel
    rw [hp, e] at h2
    have hpq : ⟪p, q⟫_ℝ = 1 := by rw [real_inner_comm]; linarith
    obtain ⟨r, hr1, hr⟩ := exists_dualNorm_le_one_inner_eq (φ := φ) q
    have h3 := hq' r
    rw [hp, inner_sub_right, real_inner_comm r q, hr, real_inner_comm p q, hpq] at h3
    have h4 := φ.inner_le_dualNorm_mul p q
    rw [hp, hpq, one_mul] at h4
    exact ⟨le_antisymm (by linarith) h4, hpq⟩
  · rintro ⟨hq1, hpq⟩ r
    have hqp : ⟪q, p⟫_ℝ = 1 := by rw [real_inner_comm]; exact hpq
    rw [hp, inner_sub_right, hqp]
    have := φ.inner_le_dualNorm_mul r q
    rw [hq1, mul_one, real_inner_comm] at this
    linarith

/-! ### Facet cones -/

/-- When `φ*(p) = 1`, `𝒬_p` is the set where the inequality `⟨p, q⟩ ≤ φ*(p) φ(q)` is an equality. -/
lemma mem_facetCone_iff_inner_eq_dualNorm_mul {p q : Plane} (hp : φ.dualNorm p = 1) :
    q ∈ φ.facetCone p ↔ ⟪p, q⟫_ℝ = φ.dualNorm p * φ q := by
  rw [mem_facetCone_iff, hp, one_mul, real_inner_comm]

lemma mem_facetCone_iff_le {p q : Plane} (hp : φ.dualNorm p ≤ 1) :
    q ∈ φ.facetCone p ↔ φ q ≤ ⟪q, p⟫_ℝ := by
  rw [mem_facetCone_iff]
  refine ⟨fun h => h.ge, fun h => le_antisymm ?_ h⟩
  rw [real_inner_comm p q]
  calc ⟪p, q⟫_ℝ ≤ φ.dualNorm p * φ q := φ.inner_le_dualNorm_mul p q
    _ ≤ 1 * φ q := mul_le_mul_of_nonneg_right hp (apply_nonneg _ _)
    _ = φ q := one_mul _

lemma smul_mem_facetCone {p q : Plane} {t : ℝ} (ht : 0 ≤ t) (hq : q ∈ φ.facetCone p) :
    t • q ∈ φ.facetCone p := by
  rw [mem_facetCone_iff] at hq ⊢
  rw [real_inner_smul_left, hq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ht]

lemma add_mem_facetCone {p x y : Plane} (hp : φ.dualNorm p ≤ 1) (hx : x ∈ φ.facetCone p)
    (hy : y ∈ φ.facetCone p) : x + y ∈ φ.facetCone p := by
  rw [mem_facetCone_iff_le hp] at hx hy ⊢
  rw [inner_add_left]
  exact (map_add_le_add _ _ _).trans (add_le_add hx hy)

/-- `𝒬_p` is a pointed cone: `𝒬_p ∩ -𝒬_p = {0}`. -/
lemma eq_zero_of_mem_facetCone_of_neg_mem {p x : Plane} (hx : x ∈ φ.facetCone p)
    (hx' : -x ∈ φ.facetCone p) : x = 0 := by
  rw [mem_facetCone_iff] at hx hx'
  rw [inner_neg_left, map_neg_eq_map, ← hx] at hx'
  apply φ.eq_zero_of_map_eq_zero
  linarith

/-- `𝒬_p = cone(∂φ*(p))` whenever `φ*(p) = 1` (stated in Section 2.1 for
`p ∈ 𝒩*`). -/
theorem facetCone_eq_coneOf_subdiff {p : Plane} (hp : φ.dualNorm p = 1) :
    φ.facetCone p = coneOf (subdiff φ.dualNorm p) := by
  rw [subdiff_dualNorm_eq hp]
  ext q
  constructor
  · intro hq
    rw [mem_facetCone_iff] at hq
    rcases eq_or_ne q 0 with rfl | hq0
    · obtain ⟨s, hs1, hs⟩ := exists_dualNorm_eq (φ := φ) p
      exact ⟨0, le_rfl, s, ⟨hs1, hs.trans hp⟩, (zero_smul ℝ s).symm⟩
    · refine ⟨φ q, apply_nonneg _ _, (φ q)⁻¹ • q, ⟨φ.apply_inv_smul_self hq0, ?_⟩, ?_⟩
      · rw [inner_smul_right, real_inner_comm, hq, inv_mul_cancel₀ (φ.apply_pos hq0).ne']
      · rw [smul_smul, mul_inv_cancel₀ (φ.apply_pos hq0).ne', one_smul]
  · rintro ⟨a, ha, s, ⟨hs1, hs⟩, rfl⟩
    rw [mem_facetCone_iff, real_inner_smul_left, real_inner_comm, hs, map_smul_eq_mul, hs1,
      Real.norm_eq_abs, abs_of_nonneg ha]

/-! ### The basis `{w_p, v_p}` (eq. `eq:normball-facets`) -/

/-- Normalizing the two extreme rays `a, b` of `𝒬_p = cone{a, b}` (with `a × b > 0`) gives a basis
`{w, v} = {-b/|b|, a/|a|}` as in eq. `eq:normball-facets`. -/
lemma isFlatConeBasis_of_eq_cone {p a b : Plane} (ha : a ≠ 0) (hb : b ≠ 0) (hab : 0 < cross a b)
    (h : φ.facetCone p = {x | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • a + β • b}) :
    φ.IsFlatConeBasis p (-(‖b‖⁻¹ • b)) (‖a‖⁻¹ • a) := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hb' : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb']
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha']
  · rw [cross_neg_left, cross_smul_left, cross_smul_right, cross_comm a b]
    have hpos : 0 < ‖b‖⁻¹ * (‖a‖⁻¹ * cross a b) :=
      mul_pos (inv_pos.mpr (norm_pos_iff.mpr hb)) (mul_pos (inv_pos.mpr (norm_pos_iff.mpr ha)) hab)
    calc (0 : ℝ) < ‖b‖⁻¹ * (‖a‖⁻¹ * cross a b) := hpos
      _ = _ := by ring
  · rw [h]
    ext x
    constructor
    · rintro ⟨α, β, hα, hβ, rfl⟩
      refine ⟨α * ‖a‖, β * ‖b‖, mul_nonneg hα (norm_nonneg _), mul_nonneg hβ (norm_nonneg _), ?_⟩
      rw [smul_neg, sub_neg_eq_add, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ ha', mul_one,
        mul_assoc, mul_inv_cancel₀ hb', mul_one]
    · rintro ⟨c, d, hc, hd, rfl⟩
      refine ⟨c * ‖a‖⁻¹, d * ‖b‖⁻¹, mul_nonneg hc (inv_nonneg.mpr (norm_nonneg _)),
        mul_nonneg hd (inv_nonneg.mpr (norm_nonneg _)), ?_⟩
      rw [smul_neg, sub_neg_eq_add, smul_smul, smul_smul]

/-- For `p ∈ 𝒩*` there is a basis `{w, v}` with `|w| = |v| = 1`, `w × v > 0` and
`𝒬_p = {c v - d w | c, d ≥ 0}` (eq. `eq:normball-facets`).
Proof: `∂φ*(p) = {q | φ(q) = 1, ⟨p, q⟩ = 1}` is a compact convex subset of the line `{⟨p, ·⟩ = 1}` with at
least two points, i.e. a nondegenerate segment `[a, b]`, and `𝒬_p = cone(∂φ*(p)) = cone{a, b}`. -/
theorem exists_isFlatConeBasis {p : Plane} (hp : p ∈ φ.cornerSet) :
    ∃ w v, φ.IsFlatConeBasis p w v := by
  obtain ⟨hp1, hns⟩ := hp
  have hp0 := ne_zero_of_dualNorm_eq_one hp1
  rw [subdiff_dualNorm_eq hp1] at hns
  set S := {q : Plane | φ q = 1 ∧ ⟪p, q⟫_ℝ = 1} with hS
  have hScpt : IsCompact S := φ.isCompact_unitSphere.of_isClosed_subset
    ((isClosed_eq φ.continuous continuous_const).inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)) fun q hq => hq.1
  obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ := Set.not_subsingleton_iff.mp hns
  have hg : Continuous fun q : Plane => ⟪q, perp p⟫_ℝ := continuous_id.inner continuous_const
  obtain ⟨a, ha, hamin⟩ := hScpt.exists_isMinOn ⟨s₁, hs₁⟩ hg.continuousOn
  obtain ⟨b, hb, hbmax⟩ := hScpt.exists_isMaxOn ⟨s₁, hs₁⟩ hg.continuousOn
  have hmin : ∀ s ∈ S, ⟪a, perp p⟫_ℝ ≤ ⟪s, perp p⟫_ℝ := fun s hs => isMinOn_iff.mp hamin s hs
  have hmax : ∀ s ∈ S, ⟪s, perp p⟫_ℝ ≤ ⟪b, perp p⟫_ℝ := fun s hs => isMaxOn_iff.mp hbmax s hs
  have hinS : ∀ s ∈ S, ⟪s, p⟫_ℝ = 1 := fun s hs => by rw [real_inner_comm]; exact hs.2
  have hlt : ⟪a, perp p⟫_ℝ < ⟪b, perp p⟫_ℝ := by
    by_contra hle
    rw [not_lt] at hle
    apply hs₁₂
    apply eq_of_inner_eq_of_inner_perp_eq hp0 ((hinS _ hs₁).trans (hinS _ hs₂).symm)
    linarith [hmin _ hs₁, hmax _ hs₁, hmin _ hs₂, hmax _ hs₂]
  have hne0 : ∀ s ∈ S, s ≠ 0 := fun s hs h0 => by
    have := hs.1; rw [h0, map_zero] at this; exact zero_ne_one this
  have hcross : 0 < cross a b := by
    have hid := inner_mul_inner_perp_sub a b p
    simp only [hinS a ha, hinS b hb, one_mul, mul_one] at hid
    have hpp : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.mpr hp0
    have : 0 < ⟪p, p⟫_ℝ * cross a b := by rw [← hid]; linarith
    exact pos_of_mul_pos_right this hpp.le
  refine ⟨_, _, isFlatConeBasis_of_eq_cone (hne0 a ha) (hne0 b hb) hcross ?_⟩
  have haQ : a ∈ φ.facetCone p := by rw [mem_facetCone_iff, hinS a ha, ha.1]
  have hbQ : b ∈ φ.facetCone p := by rw [mem_facetCone_iff, hinS b hb, hb.1]
  ext x
  constructor
  · intro hx
    rw [facetCone_eq_coneOf_subdiff hp1, subdiff_dualNorm_eq hp1] at hx
    obtain ⟨t, ht, s, hs, rfl⟩ := hx
    have hden : 0 < ⟪b, perp p⟫_ℝ - ⟪a, perp p⟫_ℝ := sub_pos.mpr hlt
    set l := (⟪s, perp p⟫_ℝ - ⟪a, perp p⟫_ℝ) / (⟪b, perp p⟫_ℝ - ⟪a, perp p⟫_ℝ) with hl
    have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr (hmin s hs)) hden.le
    have hl1 : l ≤ 1 := (div_le_one hden).mpr (by linarith [hmax s hs])
    have hs_eq : s = (1 - l) • a + l • b := by
      apply eq_of_inner_eq_of_inner_perp_eq hp0
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hinS s hs, hinS a ha,
          hinS b hb]
        ring
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hl]
        field_simp
        ring
    refine ⟨t * (1 - l), t * l, mul_nonneg ht (by linarith), mul_nonneg ht hl0, ?_⟩
    rw [hs_eq, smul_add, smul_smul, smul_smul]
  · rintro ⟨α, β, hα, hβ, rfl⟩
    exact add_mem_facetCone hp1.le (smul_mem_facetCone hα haQ) (smul_mem_facetCone hβ hbQ)

/-- **Existence of `{w_p, v_p}`** (eq. `eq:normball-facets`):
for `p ∈ 𝒩*`, the chosen pair `(w_p, v_p) = (PlanarNorm.flatW φ p, PlanarNorm.flatV φ p)` satisfies
`|w_p| = |v_p| = 1`, `w_p × v_p > 0` and `𝒬_p = {c v_p - d w_p | c, d ≥ 0}`. -/
theorem isFlatConeBasis_flatW_flatV {p : Plane} (hp : p ∈ φ.cornerSet) :
    φ.IsFlatConeBasis p (φ.flatW p) (φ.flatV p) := by
  have h : ∃ wv : Plane × Plane, φ.IsFlatConeBasis p wv.1 wv.2 := by
    obtain ⟨w, v, hwv⟩ := exists_isFlatConeBasis hp
    exact ⟨(w, v), hwv⟩
  unfold flatW flatV flatBasis
  rw [dif_pos h]
  exact h.choose_spec

/-! ### Boundary facets and corners: eq. `eq:facets_characterize` -/

/-- **eq. `eq:facets_characterize`**: the unit ball `{φ ≤ 1}`
has a boundary facet (the main assumption, eq. `eq:linear-assumption`) iff `𝒩* ≠ ∅`. -/
theorem hasBoundaryFacet_iff_cornerSet_nonempty : φ.HasBoundaryFacet ↔ φ.cornerSet.Nonempty := by
  constructor
  · rintro ⟨a, b, hab, hseg⟩
    have ha : φ a = 1 := hseg (left_mem_segment ℝ a b)
    have hb : φ b = 1 := hseg (right_mem_segment ℝ a b)
    have hm : φ ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = 1 :=
      hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨r, hr1, hrm⟩ := exists_dualNorm_le_one_inner_eq (φ := φ) ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
    have hm0 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ≠ 0 := by
      intro h; rw [h, map_zero] at hm; exact zero_ne_one hm
    have hr : φ.dualNorm r = 1 := le_antisymm hr1 (by
      have := φ.div_le_dualNorm r hm0
      rwa [hrm, hm, div_one] at this)
    have hra := φ.inner_le_dualNorm_mul r a
    have hrb := φ.inner_le_dualNorm_mul r b
    rw [hr, one_mul, ha] at hra
    rw [hr, one_mul, hb] at hrb
    rw [hm, inner_add_right, inner_smul_right, inner_smul_right] at hrm
    refine ⟨r, hr, ?_⟩
    rw [subdiff_dualNorm_eq hr, Set.not_subsingleton_iff]
    exact ⟨a, ⟨ha, by linarith⟩, b, ⟨hb, by linarith⟩, hab⟩
  · rintro ⟨p, hp1, hns⟩
    rw [subdiff_dualNorm_eq hp1, Set.not_subsingleton_iff] at hns
    obtain ⟨a, ⟨ha1, hpa⟩, b, ⟨hb1, hpb⟩, hab⟩ := hns
    refine ⟨a, b, hab, ?_⟩
    rintro z ⟨μ, ν, hμ, hν, hμν, rfl⟩
    show φ (μ • a + ν • b) = 1
    apply le_antisymm
    · calc φ (μ • a + ν • b) ≤ φ (μ • a) + φ (ν • b) := map_add_le_add _ _ _
        _ = μ + ν := by
          rw [map_smul_eq_mul, map_smul_eq_mul, ha1, hb1, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hμ, abs_of_nonneg hν, mul_one, mul_one]
        _ = 1 := hμν
    · have := φ.inner_le_dualNorm_mul p (μ • a + ν • b)
      rw [hp1, one_mul, inner_add_right, inner_smul_right, inner_smul_right, hpa, hpb] at this
      linarith

/-! ### Negation: eq. `eq:negation-thing` -/

lemma subdiff_dualNorm_neg (p : Plane) : subdiff φ.dualNorm (-p) = -subdiff φ.dualNorm p := by
  ext q
  simp only [Set.mem_neg, subdiff, Set.mem_setOf_eq, dualNorm_neg]
  constructor
  · intro hq r
    have := hq (-r)
    have e : -r - -p = -(r - p) := by abel
    rw [dualNorm_neg, e, inner_neg_right] at this
    rw [inner_neg_left]; exact this
  · intro hq r
    have := hq (-r)
    have e : -r - p = -(r - -p) := by abel
    rw [dualNorm_neg, e, inner_neg_left, inner_neg_right, neg_neg] at this
    exact this

lemma subsingleton_neg_iff {s : Set Plane} : (-s).Subsingleton ↔ s.Subsingleton := by
  constructor
  · intro h x hx y hy
    exact neg_injective (h (show - -x ∈ s by rwa [neg_neg]) (show - -y ∈ s by rwa [neg_neg]))
  · intro h x hx y hy
    exact neg_injective (h hx hy)

/-- `𝒩*` is invariant under negation:
`p ∈ 𝒩*` iff `-p ∈ 𝒩*`, since `∂φ*(-p) = -∂φ*(p)`. -/
theorem neg_mem_cornerSet_iff {p : Plane} : -p ∈ φ.cornerSet ↔ p ∈ φ.cornerSet := by
  simp only [cornerSet, Set.mem_setOf_eq, dualNorm_neg, subdiff_dualNorm_neg, subsingleton_neg_iff]

/-- **eq. `eq:negation-thing`**, first half: `𝒬_{-p} = -𝒬_p`
(for every `p`). -/
theorem facetCone_neg (p : Plane) : φ.facetCone (-p) = -φ.facetCone p := by
  ext q
  rw [Set.mem_neg, mem_facetCone_iff, mem_facetCone_iff, inner_neg_right, inner_neg_left,
    map_neg_eq_map]

namespace IsFlatConeBasis

variable {p w v : Plane}

lemma v_mem (h : φ.IsFlatConeBasis p w v) : v ∈ φ.facetCone p := by
  rw [h.2.2.2]; exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩

lemma neg_w_mem (h : φ.IsFlatConeBasis p w v) : -w ∈ φ.facetCone p := by
  rw [h.2.2.2]; exact ⟨0, 1, le_rfl, zero_le_one, by simp⟩

lemma cross_v_nonneg (h : φ.IsFlatConeBasis p w v) {x : Plane} (hx : x ∈ φ.facetCone p) :
    0 ≤ cross v x := by
  rw [h.2.2.2] at hx
  obtain ⟨c, d, -, hd, rfl⟩ := hx
  have : cross v (c • v - d • w) = d * cross w v := by
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this]; exact mul_nonneg hd h.2.2.1.le

lemma cross_w_nonneg (h : φ.IsFlatConeBasis p w v) {x : Plane} (hx : x ∈ φ.facetCone p) :
    0 ≤ cross w x := by
  rw [h.2.2.2] at hx
  obtain ⟨c, d, hc, -, rfl⟩ := hx
  have : cross w (c • v - d • w) = c * cross w v := by
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this]; exact mul_nonneg hc h.2.2.1.le

/-- `𝒬_p = {x | v × x ≥ 0, w × x ≥ 0}`. -/
lemma facetCone_eq (h : φ.IsFlatConeBasis p w v) :
    φ.facetCone p = {x | 0 ≤ cross v x ∧ 0 ≤ cross w x} := by
  ext x
  refine ⟨fun hx => ⟨h.cross_v_nonneg hx, h.cross_w_nonneg hx⟩, fun ⟨hv, hw⟩ => ?_⟩
  have hpos := h.2.2.1
  rw [h.2.2.2]
  refine ⟨cross w x / cross w v, cross v x / cross w v, div_nonneg hw hpos.le,
    div_nonneg hv hpos.le, ?_⟩
  calc x = (cross w v)⁻¹ • (cross w v • x) := by
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = _ := by rw [cross_smul_eq, smul_sub, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

/-- The basis of eq. `eq:normball-facets` is unique when it exists. -/
theorem unique {w' v' : Plane} (h : φ.IsFlatConeBasis p w v) (h' : φ.IsFlatConeBasis p w' v') :
    w' = w ∧ v' = v := by
  constructor
  · have h1 := h.cross_w_nonneg h'.neg_w_mem
    have h2 := h'.cross_w_nonneg h.neg_w_mem
    rw [cross_neg_right] at h1 h2
    rw [cross_comm w w'] at h2
    rcases eq_or_eq_neg_of_cross_eq_zero h.1 h'.1 (by linarith) with e | e
    · exact e
    · exfalso
      have hw : w ∈ φ.facetCone p := by have := h'.neg_w_mem; rwa [e, neg_neg] at this
      have h0 := eq_zero_of_mem_facetCone_of_neg_mem hw h.neg_w_mem
      have := h.1; rw [h0, norm_zero] at this; exact zero_ne_one this
  · have h1 := h.cross_v_nonneg h'.v_mem
    have h2 := h'.cross_v_nonneg h.v_mem
    rw [cross_comm v v'] at h2
    rcases eq_or_eq_neg_of_cross_eq_zero h.2.1 h'.2.1 (by linarith) with e | e
    · exact e
    · exfalso
      have hv : -v ∈ φ.facetCone p := e ▸ h'.v_mem
      have h0 := eq_zero_of_mem_facetCone_of_neg_mem h.v_mem hv
      have := h.2.1; rw [h0, norm_zero] at this; exact zero_ne_one this

/-- If `{w, v}` is the basis for `p`, then `{-w, -v}` is the basis for `-p`. -/
theorem neg (h : φ.IsFlatConeBasis p w v) : φ.IsFlatConeBasis (-p) (-w) (-v) := by
  refine ⟨by rw [norm_neg]; exact h.1, by rw [norm_neg]; exact h.2.1,
    by rw [cross_neg_left, cross_neg_right, neg_neg]; exact h.2.2.1, ?_⟩
  rw [facetCone_neg, h.2.2.2]
  ext x
  rw [Set.mem_neg]
  constructor
  · rintro ⟨c, d, hc, hd, hx⟩
    refine ⟨c, d, hc, hd, ?_⟩
    rw [neg_eq_iff_eq_neg] at hx
    rw [hx, smul_neg, smul_neg]; abel
  · rintro ⟨c, d, hc, hd, rfl⟩
    exact ⟨c, d, hc, hd, by rw [smul_neg, smul_neg]; abel⟩

end IsFlatConeBasis

lemma isFlatConeBasis_flatW_flatV_of_exists {p : Plane} (h : ∃ w v, φ.IsFlatConeBasis p w v) :
    φ.IsFlatConeBasis p (φ.flatW p) (φ.flatV p) := by
  have h' : ∃ wv : Plane × Plane, φ.IsFlatConeBasis p wv.1 wv.2 := by
    obtain ⟨w, v, hwv⟩ := h
    exact ⟨(w, v), hwv⟩
  unfold flatW flatV flatBasis
  rw [dif_pos h']
  exact h'.choose_spec

lemma flatW_flatV_of_not_exists {p : Plane} (h : ¬∃ w v, φ.IsFlatConeBasis p w v) :
    φ.flatW p = 0 ∧ φ.flatV p = 0 := by
  have h' : ¬∃ wv : Plane × Plane, φ.IsFlatConeBasis p wv.1 wv.2 := fun ⟨wv, hwv⟩ => h ⟨_, _, hwv⟩
  unfold flatW flatV flatBasis
  rw [dif_neg h']
  exact ⟨rfl, rfl⟩

/-- `w_{-p} = -w_p` and `v_{-p} = -v_p` (for every `p`; both sides are `0` when there is no basis). -/
theorem flatW_neg_and_flatV_neg (p : Plane) :
    φ.flatW (-p) = -φ.flatW p ∧ φ.flatV (-p) = -φ.flatV p := by
  by_cases h : ∃ w v, φ.IsFlatConeBasis p w v
  · exact (isFlatConeBasis_flatW_flatV_of_exists h).neg.unique
      (isFlatConeBasis_flatW_flatV_of_exists ⟨_, _, (isFlatConeBasis_flatW_flatV_of_exists h).neg⟩)
  · have h' : ¬∃ w v, φ.IsFlatConeBasis (-p) w v := fun ⟨w, v, hwv⟩ =>
      h ⟨-w, -v, by simpa using hwv.neg⟩
    obtain ⟨hw, hv⟩ := flatW_flatV_of_not_exists h
    obtain ⟨hw', hv'⟩ := flatW_flatV_of_not_exists h'
    rw [hw, hv, hw', hv', neg_zero]
    exact ⟨rfl, rfl⟩

/-- **eq. `eq:negation-thing`**, second half: `Q_{-p} = -Q_p`
(for every `p`). -/
theorem flatCone_neg (p : Plane) : φ.flatCone (-p) = -φ.flatCone p := by
  obtain ⟨hw, hv⟩ := flatW_neg_and_flatV_neg (φ := φ) p
  ext x
  rw [Set.mem_neg]
  simp only [flatCone, Set.mem_setOf_eq, hw, hv]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, b, ha, hb, by rw [smul_neg, smul_neg]; abel⟩
  · rintro ⟨a, b, ha, hb, hx⟩
    refine ⟨a, b, ha, hb, ?_⟩
    rw [neg_eq_iff_eq_neg] at hx
    rw [hx, smul_neg, smul_neg]; abel

/-- For `p ∈ 𝒩*`, `𝒬_p = {x | v_p × x ≥ 0, w_p × x ≥ 0}`. -/
theorem facetCone_eq_setOf_cross {p : Plane} (hp : p ∈ φ.cornerSet) :
    φ.facetCone p = {x | 0 ≤ cross (φ.flatV p) x ∧ 0 ≤ cross (φ.flatW p) x} :=
  (isFlatConeBasis_flatW_flatV hp).facetCone_eq

/-- For `p ∈ 𝒩*`, `Q_p = {x | v_p × x ≤ 0, w_p × x ≥ 0}`. -/
theorem flatCone_eq_setOf_cross {p : Plane} (hp : p ∈ φ.cornerSet) :
    φ.flatCone p = {x | cross (φ.flatV p) x ≤ 0 ∧ 0 ≤ cross (φ.flatW p) x} := by
  have hpos := (isFlatConeBasis_flatW_flatV hp).2.2.1
  set w := φ.flatW p
  set v := φ.flatV p
  ext x
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    have e1 : cross v (a • w + b • v) = -(a * cross w v) := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : cross w (a • w + b • v) = b * cross w v := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [Set.mem_setOf_eq, e1, e2]
    exact ⟨neg_nonpos.mpr (mul_nonneg ha hpos.le), mul_nonneg hb hpos.le⟩
  · rintro ⟨hv, hw⟩
    refine ⟨-cross v x / cross w v, cross w x / cross w v, div_nonneg (neg_nonneg.mpr hv) hpos.le,
      div_nonneg hw hpos.le, ?_⟩
    calc x = (cross w v)⁻¹ • (cross w v • x) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      _ = _ := by
          rw [cross_smul_eq, smul_sub, smul_smul, smul_smul, neg_div, neg_smul, div_eq_inv_mul,
            div_eq_inv_mul]
          abel

/-! ### Interiors of the facet cones; countability of `𝒩*` -/

/-- For `p ∈ 𝒩*`, `int 𝒬_p ≠ ∅`: it contains `v_p - w_p`. -/
theorem interior_facetCone_nonempty {p : Plane} (hp : p ∈ φ.cornerSet) :
    (interior (φ.facetCone p)).Nonempty := by
  have h := isFlatConeBasis_flatW_flatV hp
  set w := φ.flatW p
  set v := φ.flatV p
  have hopen : IsOpen {x : Plane | 0 < cross v x ∧ 0 < cross w x} :=
    (isOpen_lt continuous_const (continuous_cross_right v)).inter
      (isOpen_lt continuous_const (continuous_cross_right w))
  refine ⟨v - w, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hopen.mem_nhds ?_) ?_)⟩
  · have e1 : cross v (v - w) = cross w v := by simp only [cross, PiLp.sub_apply]; ring
    have e2 : cross w (v - w) = cross w v := by simp only [cross, PiLp.sub_apply]; ring
    exact ⟨e1 ▸ h.2.2.1, e2 ▸ h.2.2.1⟩
  · intro x hx
    rw [h.facetCone_eq]
    exact ⟨hx.1.le, hx.2.le⟩

/-- The interiors of `𝒬_p` and `𝒬_{p'}` are disjoint when `p ≠ p'`:
on `𝒬_p ∩ 𝒬_{p'}`, `⟨·, p - p'⟩ = φ - φ = 0`. -/
theorem disjoint_interior_facetCone {p p' : Plane} (hpp' : p ≠ p') :
    Disjoint (interior (φ.facetCone p)) (interior (φ.facetCone p')) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  set U := interior (φ.facetCone p) ∩ interior (φ.facetCone p')
  have hU : U ∈ nhds x := Filter.inter_mem (isOpen_interior.mem_nhds hx) (isOpen_interior.mem_nhds hx')
  have key : ∀ y ∈ U, ⟪y, p - p'⟫_ℝ = 0 := by
    rintro y ⟨hy, hy'⟩
    have h1 := interior_subset hy
    have h2 := interior_subset hy'
    rw [mem_facetCone_iff] at h1 h2
    rw [inner_sub_right, h1, h2, sub_self]
  have hline : Filter.Tendsto (fun t : ℝ => x + t • (p - p')) (nhds 0) (nhds x) :=
    (by fun_prop : Continuous fun t : ℝ => x + t • (p - p')).tendsto' 0 x (by simp)
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + t • (p - p') ∈ U ∧ t ∈ Set.Ioi 0 :=
    ((hline.eventually hU).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, htU, ht⟩ := hev.exists
  have h0 := key x ⟨hx, hx'⟩
  have h1 := key _ htU
  rw [inner_add_left, real_inner_smul_left, h0, zero_add] at h1
  have hd : ⟪p - p', p - p'⟫_ℝ = 0 := (mul_eq_zero.mp h1).resolve_left (Set.mem_Ioi.mp ht).ne'
  exact hpp' (sub_eq_zero.mp (inner_self_eq_zero.mp hd))

/-- The cones `{int 𝒬_p | p ∈ 𝒩*}` are pairwise disjoint. -/
theorem pairwiseDisjoint_interior_facetCone :
    φ.cornerSet.PairwiseDisjoint fun p => interior (φ.facetCone p) :=
  fun _ _ _ _ h => disjoint_interior_facetCone h

/-- `𝒩*` is countable: the cones `int 𝒬_p`, `p ∈ 𝒩*`, are
nonempty, open and pairwise disjoint, and `ℝ²` is separable. -/
theorem countable_cornerSet : φ.cornerSet.Countable :=
  pairwiseDisjoint_interior_facetCone.countable_of_isOpen (fun _ _ => isOpen_interior)
    fun _ hp => interior_facetCone_nonempty hp

end PlanarNorm

end ParetoPeeling
