import ParetoPeeling.Statements.Section8
import ParetoPeeling.Proofs.Sec2.Durier

/-!
# Theorem 8.2: Pareto hulls for regular polygon norms approach the convex hull

`thm82 : Thm82ConvexHullStmt` (`theorem:convergence-to-convex-hull`),
deduced from Theorem 2.1 (`thm21`) as the paper says, without the citation [TWW84].

* Regular polygons (`closedBall_subset_convexHull_polygon`): the convex hull of `c + r e(θ + 2πj/k)`,
  `j < k`, contains the closed ball of radius `r cos(π/k)` about `c` (separation, and every direction is within
  `π/k` of a vertex direction). For a norm whose unit ball is such a polygon, `‖z‖ ≤ r cos(π/k) ⇒ φ(z) ≤ 1` and
  `φ(z) ≤ 1 ⇒ ‖z‖ ≤ r` (`regularPolygonBall_radii`; symmetry of `{φ ≤ 1}`).
* Flat cones (`one_add_inner_flatW_flatV_le`): if `B(0, ρ) ⊆ {φ ≤ 1} ⊆ B(0, R)` and `R² ≤ 2ρ²`, the flat-cone basis
  of every `p` satisfies `1 + ⟨w_p, v_p⟩ ≤ 2(R² - ρ²)/R²`: the facet `[v_p/φ(v_p), -w_p/φ(w_p)]` lies on `{φ = 1}`, so
  its midpoint has norm at least `ρ`. For the regular `k`-gon this is `2 sin²(π/k) ≤ 2π²/k²`: the flat cones open up
  to half-planes.
* Theorem 2.1: if `B(x, δ) ⊆ conv(A)`, every open half-plane `x + int(H_u)` meets `A`, and so does `x + int(Q_p)`
  as soon as `(1 + ⟨w_p, v_p⟩) D² < δ² (1 - ⟨w_p, v_p⟩)` (`D` bounds `‖a - x‖`), so `x ∈ int(𝒫_k(A))`.
-/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

namespace Thm82

/-- A strict convex combination bound. -/
lemma convex_combo_lt {a b X Y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hX : X < c) (hY : Y < c) :
    a * X + b * Y < c := by
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · linarith [mul_lt_mul_of_pos_left hX ha', mul_le_mul_of_nonneg_left hY.le hb]
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith

/-- Every unit vector `(a, b)` is `(cos α, sin α)` for some `α`. -/
lemma exists_angle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ α : ℝ, Real.cos α = a ∧ Real.sin α = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
  have hs : Real.sqrt (1 - a ^ 2) = |b| := by
    rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 b with hb | hb
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos, hs, abs_of_nonneg hb]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_nonpos hb, neg_neg]

/-- Every direction is within `π/k` of one of the `k` directions `θ + 2πj/k`. -/
lemma exists_vertex_close {k : ℕ} (hk : 0 < k) (α θ : ℝ) :
    ∃ j : Fin k, Real.cos (Real.pi / k) ≤ Real.cos (α - (θ + 2 * Real.pi * (j : ℕ) / k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set t : ℝ := (α - θ) * k / (2 * Real.pi) with ht
  set n : ℤ := round t with hn
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have hj0 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg _ hkz.ne'
  have hjk : n % (k : ℤ) < k := Int.emod_lt_of_pos _ hkz
  refine ⟨⟨(n % (k : ℤ)).toNat, by omega⟩, ?_⟩
  have hjcast : (((n % (k : ℤ)).toNat : ℕ) : ℝ) = ((n % (k : ℤ) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj0]
  rw [hjcast]
  have hdecomp : (n % (k : ℤ) : ℤ) = n - k * (n / k) := by
    exact Int.emod_def n k
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : α - (θ + 2 * Real.pi * ((n % (k : ℤ) : ℤ) : ℝ) / k) =
      2 * Real.pi * (t - n) / k + ((n / (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdecomp]
    push_cast
    rw [ht]
    field_simp
    ring
  rw [key, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (2 * Real.pi * (t - n) / k)]
  have hround : |t - n| ≤ 1 / 2 := by rw [hn]; exact abs_sub_round t
  have habs : |2 * Real.pi * (t - n) / k| ≤ Real.pi / k := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hk',
      div_le_div_iff_of_pos_right hk']
    nlinarith
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ habs
  rw [div_le_iff₀ hk']
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- The vertices `c + r e(θ + 2πj/k)` of a regular `k`-gon. -/
noncomputable def polygonVertex (k : ℕ) (c : Plane) (r θ : ℝ) (j : Fin k) : Plane :=
  c + r • pt (Real.cos (θ + 2 * Real.pi * j / k)) (Real.sin (θ + 2 * Real.pi * j / k))

/-- A regular `k`-gon contains the closed ball of radius `r cos(π/k)` about its centre. -/
lemma closedBall_subset_convexHull_polygon {k : ℕ} (hk : 0 < k) (c : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Metric.closedBall c (r * Real.cos (Real.pi / k)) ⊆
      convexHull ℝ (Set.range (polygonVertex k c r θ)) := by
  intro z hz
  by_contra hzn
  have hfin : (Set.range (polygonVertex k c r θ)).Finite := Set.finite_range _
  have hcpt : IsCompact (convexHull ℝ (Set.range (polygonVertex k c r θ))) :=
    Durier.isCompact_convexHull hfin.isCompact
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcpt.isClosed hzn
  set g : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hg : ∀ y, f y = ⟪g, y⟫_ℝ := fun y => (InnerProductSpace.toDual_symm_apply).symm
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 := hfu _ (subset_convexHull ℝ _ (Set.mem_range_self (⟨0, hk⟩ : Fin k)))
    rw [hg, h0, inner_zero_left] at h1
    rw [hg, h0, inner_zero_left] at hux
    linarith
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hunit : (g 0 / ‖g‖) ^ 2 + (g 1 / ‖g‖) ^ 2 = 1 := by
    have h := norm_sq_eq_coord g
    field_simp
    linarith
  obtain ⟨α, hα1, hα2⟩ := exists_angle hunit
  obtain ⟨j, hj⟩ := exists_vertex_close hk α θ
  have hvert : f (polygonVertex k c r θ j) = ⟪g, c⟫_ℝ + r * ‖g‖ *
      Real.cos (α - (θ + 2 * Real.pi * (j : ℕ) / k)) := by
    rw [hg, polygonVertex, inner_add_right, real_inner_smul_right, inner_eq_coord g (pt _ _), pt_zero,
      pt_one, Real.cos_sub, hα1, hα2]
    field_simp
  have hz' : f z ≤ ⟪g, c⟫_ℝ + r * ‖g‖ * Real.cos (Real.pi / k) := by
    rw [hg, show z = c + (z - c) by abel, inner_add_right]
    have h1 := real_inner_le_norm g (z - c)
    have h2 : ‖z - c‖ ≤ r * Real.cos (Real.pi / k) := by rw [← dist_eq_norm]; exact hz
    nlinarith
  have h3 := hfu _ (subset_convexHull ℝ _ (Set.mem_range_self j))
  rw [hvert] at h3
  nlinarith [mul_pos hr hgn]

/-- A regular `k`-gon is contained in the closed ball of radius `r` about its centre. -/
lemma convexHull_polygon_subset_closedBall (k : ℕ) (c : Plane) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    convexHull ℝ (Set.range (polygonVertex k c r θ)) ⊆ Metric.closedBall c r := by
  refine convexHull_min ?_ (convex_closedBall c r)
  rintro _ ⟨j, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, polygonVertex, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  have h := norm_sq_eq_coord (pt (Real.cos (θ + 2 * Real.pi * j / k)) (Real.sin (θ + 2 * Real.pi * j / k)))
  simp only [pt_zero, pt_one] at h
  have h1 : ‖pt (Real.cos (θ + 2 * Real.pi * j / k)) (Real.sin (θ + 2 * Real.pi * j / k))‖ = 1 := by
    have h2 := Real.cos_sq_add_sin_sq (θ + 2 * Real.pi * j / k)
    have : ‖pt (Real.cos (θ + 2 * Real.pi * j / k)) (Real.sin (θ + 2 * Real.pi * j / k))‖ ^ 2 = 1 := by
      rw [h]; nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  rw [h1, mul_one]

end Thm82

namespace PlanarNorm

open Thm82

/-- For a norm whose unit ball is a regular `k`-gon of circumradius `r`: `‖z‖ ≤ r cos(π/k) ⇒ φ(z) ≤ 1` and
`φ(z) ≤ 1 ⇒ ‖z‖ ≤ r`. -/
lemma regularPolygonBall_radii {φ : PlanarNorm} {k : ℕ} (hk : 0 < k) (hφ : φ.IsRegularPolygonBall k) :
    ∃ r : ℝ, 0 < r ∧ (∀ z : Plane, ‖z‖ ≤ r * Real.cos (Real.pi / k) → φ z ≤ 1) ∧
      ∀ z : Plane, φ z ≤ 1 → ‖z‖ ≤ r := by
  obtain ⟨c, r, hr, θ, hB⟩ := hφ
  have hB' : {x : Plane | φ x ≤ 1} = convexHull ℝ (Set.range (polygonVertex k c r θ)) := hB
  refine ⟨r, hr, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : z + c ∈ {x : Plane | φ x ≤ 1} := by
      rw [hB']
      refine closedBall_subset_convexHull_polygon hk c hr θ ?_
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    have h2 : -z + c ∈ {x : Plane | φ x ≤ 1} := by
      rw [hB']
      refine closedBall_subset_convexHull_polygon hk c hr θ ?_
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_neg]
    have h1' : φ (z + c) ≤ 1 := h1
    have h2' : φ (z - c) ≤ 1 := by
      have : φ (-z + c) ≤ 1 := h2
      rwa [show -z + c = -(z - c) by abel, map_neg_eq_map] at this
    have hz2 : (1 / 2 : ℝ) • (z + c) + (1 / 2 : ℝ) • (z - c) = z := by
      refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    calc φ z = φ ((1 / 2 : ℝ) • (z + c) + (1 / 2 : ℝ) • (z - c)) := by rw [hz2]
      _ ≤ φ ((1 / 2 : ℝ) • (z + c)) + φ ((1 / 2 : ℝ) • (z - c)) := map_add_le_add _ _ _
      _ = 1 / 2 * φ (z + c) + 1 / 2 * φ (z - c) := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 1 := by linarith
  · have h1 : z ∈ Metric.closedBall c r := by
      apply convexHull_polygon_subset_closedBall k c hr θ
      rw [← hB']; exact hz
    have h2 : -z ∈ Metric.closedBall c r := by
      apply convexHull_polygon_subset_closedBall k c hr θ
      rw [← hB']; show φ (-z) ≤ 1; rw [map_neg_eq_map]; exact hz
    rw [Metric.mem_closedBall, dist_eq_norm] at h1 h2
    have e1 := norm_sub_sq_real z c
    have e2 := norm_sub_sq_real (-z) c
    rw [inner_neg_left, norm_neg] at e2
    have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg ‖c‖]
    exact (abs_le_of_sq_le_sq' hsq hr.le).2

/-- The facet points of a flat-cone basis: `a = v/φ(v)`, `b = -w/φ(w)` and their midpoint lie on `{φ = 1}`. -/
lemma flatBasis_facet_points {φ : PlanarNorm} {p w v : Plane} (h : φ.IsFlatConeBasis p w v) :
    ∃ α β : ℝ, ∃ a b : Plane, 0 < α ∧ 0 < β ∧ v = α • a ∧ w = -(β • b) ∧ φ a = 1 ∧ φ b = 1 ∧
      φ ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = 1 := by
  obtain ⟨hw, hv, -, hQ⟩ := h
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨α, hαdef⟩ : ∃ α, α = φ v := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β, β = φ w := ⟨_, rfl⟩
  have hα : 0 < α := hαdef ▸ φ.apply_pos hv0
  have hβ : 0 < β := hβdef ▸ φ.apply_pos hw0
  have hmemQ : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → ⟪c • v - d • w, p⟫_ℝ = φ (c • v - d • w) := by
    intro c d hc hd
    have : c • v - d • w ∈ φ.facetCone p := by rw [hQ]; exact ⟨c, d, hc, hd, rfl⟩
    exact this
  have hvp : ⟪v, p⟫_ℝ = α := by
    have := hmemQ 1 0 zero_le_one le_rfl
    rwa [one_smul, zero_smul, sub_zero, ← hαdef] at this
  have hwp : ⟪-w, p⟫_ℝ = β := by
    have := hmemQ 0 1 le_rfl zero_le_one
    rwa [one_smul, zero_smul, zero_sub, map_neg_eq_map, ← hβdef] at this
  refine ⟨α, β, α⁻¹ • v, β⁻¹ • (-w), hα, hβ, by rw [smul_inv_smul₀ hα.ne'],
    by rw [smul_inv_smul₀ hβ.ne', neg_neg], ?_, ?_, ?_⟩
  · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hα, ← hαdef, inv_mul_cancel₀ hα.ne']
  · rw [map_smul_eq_mul, map_neg_eq_map, Real.norm_eq_abs, abs_inv, abs_of_pos hβ, ← hβdef,
      inv_mul_cancel₀ hβ.ne']
  · have hm_eq : (1 / 2 : ℝ) • (α⁻¹ • v) + (1 / 2 : ℝ) • (β⁻¹ • -w) = (α⁻¹ / 2) • v - (β⁻¹ / 2) • w := by
      refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;>
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] <;> ring
    have h := hmemQ (α⁻¹ / 2) (β⁻¹ / 2) (by positivity) (by positivity)
    rw [← hm_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hvp,
      real_inner_smul_left, hwp, inv_mul_cancel₀ hα.ne', inv_mul_cancel₀ hβ.ne'] at h
    linarith

/-- If `‖z‖ ≤ ρ ⇒ φ(z) ≤ 1`, then `φ(z) = 1 ⇒ ρ ≤ ‖z‖`. -/
lemma le_norm_of_eq_one {φ : PlanarNorm} {ρ : ℝ} (hρ : 0 < ρ) (hin : ∀ z : Plane, ‖z‖ ≤ ρ → φ z ≤ 1)
    {z : Plane} (hz : φ z = 1) : ρ ≤ ‖z‖ := by
  by_contra hlt
  push Not at hlt
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h := hin ((ρ / ‖z‖) • z) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne'])
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity), hz, mul_one,
    div_le_one hn] at h
  linarith

/-- The flat cones open up: if `B(0, ρ) ⊆ {φ ≤ 1} ⊆ B(0, R)` and `R² ≤ 2ρ²`, every flat-cone basis has
`1 + ⟨w, v⟩ ≤ 2(R² - ρ²)/R²`. -/
lemma one_add_inner_le {φ : PlanarNorm} {ρ R : ℝ} (hρ : 0 < ρ) (hR2 : R ^ 2 ≤ 2 * ρ ^ 2)
    (hin : ∀ z : Plane, ‖z‖ ≤ ρ → φ z ≤ 1) (hout : ∀ z : Plane, φ z ≤ 1 → ‖z‖ ≤ R) {p w v : Plane}
    (h : φ.IsFlatConeBasis p w v) : 1 + ⟪w, v⟫_ℝ ≤ 2 * (R ^ 2 - ρ ^ 2) / R ^ 2 := by
  have hw1 := h.1
  have hv1 := h.2.1
  obtain ⟨α, β, a, b, hα, hβ, rfl, rfl, ha, hb, hm⟩ := flatBasis_facet_points h
  have hna := hout a ha.le
  have hnb := hout b hb.le
  have hna' := le_norm_of_eq_one hρ hin ha
  have hnb' := le_norm_of_eq_one hρ hin hb
  have hnm := le_norm_of_eq_one hρ hin hm
  have hRpos : 0 < R := lt_of_lt_of_le hρ (hna'.trans hna)
  -- `α ‖a‖ = 1`, `β ‖b‖ = 1`
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα] at hv1
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hβ] at hw1
  -- `⟨a, b⟩ = 2‖m‖² - (‖a‖² + ‖b‖²)/2`
  have hm2 : ‖(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b‖ ^ 2 = (‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) / 4 := by
    rw [← smul_add, norm_smul, mul_pow, norm_add_sq_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring
  have hinner : ⟪-(β • b), α • a⟫_ℝ = -(α * β) * ⟪a, b⟫_ℝ := by
    rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm]; ring
  rw [hinner]
  have hab : 2 * ρ ^ 2 - R ^ 2 ≤ ⟪a, b⟫_ℝ := by
    have h1 := pow_le_pow_left₀ hρ.le hnm 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hna 2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hnb 2
    nlinarith
  -- `α β ⟨a, b⟩ ≥ (2ρ² - R²)/R²` since `α β = 1/(‖a‖‖b‖) ≥ 1/R²`
  have hαβ : α * β * R ^ 2 ≥ 1 := by
    have h1 : α * ‖a‖ = 1 := hv1
    have h2 : β * ‖b‖ = 1 := hw1
    have h3 : ‖a‖ * ‖b‖ ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul hna hnb (norm_nonneg _) hRpos.le
    have : α * β * (‖a‖ * ‖b‖) = 1 := by rw [show α * β * (‖a‖ * ‖b‖) = (α * ‖a‖) * (β * ‖b‖) by ring, h1, h2,
      one_mul]
    nlinarith [mul_pos hα hβ]
  rw [le_div_iff₀ (by positivity)]
  have hpos : 0 ≤ 2 * ρ ^ 2 - R ^ 2 := by linarith
  have hA : α * β * R ^ 2 * (2 * ρ ^ 2 - R ^ 2) ≤ α * β * R ^ 2 * ⟪a, b⟫_ℝ :=
    mul_le_mul_of_nonneg_left hab (mul_nonneg (mul_pos hα hβ).le (sq_nonneg R))
  have hB : 1 * (2 * ρ ^ 2 - R ^ 2) ≤ α * β * R ^ 2 * (2 * ρ ^ 2 - R ^ 2) :=
    mul_le_mul_of_nonneg_right hαβ hpos
  nlinarith [hA, hB]

/-- An open subset of the flat cone: `w × y > 0` and `y × v > 0` put `y` in `int(Q_p)`. -/
lemma mem_interior_flatCone {φ : PlanarNorm} {p : Plane} (hp : p ∈ φ.cornerSet) {y : Plane}
    (h1 : 0 < cross (φ.flatW p) y) (h2 : 0 < cross y (φ.flatV p)) : y ∈ interior (φ.flatCone p) := by
  obtain ⟨-, -, hcr, -⟩ := φ.isFlatConeBasis_flatW_flatV hp
  set w := φ.flatW p
  set v := φ.flatV p
  have hc : ∀ i : Fin 2, Continuous fun x : Plane => x i := fun i => (EuclideanSpace.proj i).continuous
  have hopen : IsOpen {y : Plane | 0 < cross w y ∧ 0 < cross y v} := by
    unfold cross
    exact (isOpen_lt continuous_const ((continuous_const.mul (hc 1)).sub (continuous_const.mul (hc 0)))).inter
      (isOpen_lt continuous_const (((hc 0).mul continuous_const).sub ((hc 1).mul continuous_const)))
  have hsub : {y : Plane | 0 < cross w y ∧ 0 < cross y v} ⊆ φ.flatCone p := by
    rintro y ⟨hy1, hy2⟩
    have hne := hcr.ne'
    refine ⟨cross y v / cross w v, cross w y / cross w v, (div_pos hy2 hcr).le, (div_pos hy1 hcr).le, ?_⟩
    refine plane_ext_iff.mpr ⟨?_, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;> unfold cross <;> ring
  exact interior_maximal hsub hopen ⟨h1, h2⟩

end PlanarNorm

namespace Thm82

/-- If `B(x, δ) ⊆ conv(A)`, then for every `u` some `a ∈ A` has `⟨u, a - x⟩ ≥ δ ‖u‖`. -/
lemma exists_inner_ge {A : Set Plane} {x : Plane} {δ : ℝ} (hδ : 0 < δ)
    (hx : Metric.closedBall x δ ⊆ convexHull ℝ A) (u : Plane) : ∃ a ∈ A, δ * ‖u‖ ≤ ⟪u, a - x⟫_ℝ := by
  by_contra hcon
  push Not at hcon
  by_cases hu : u = 0
  · obtain ⟨a, ha⟩ : A.Nonempty := by
      by_contra hA
      rw [Set.not_nonempty_iff_eq_empty] at hA
      have := hx (Metric.mem_closedBall_self hδ.le)
      rw [hA, convexHull_empty] at this
      exact this
    have := hcon a ha
    rw [hu, norm_zero, mul_zero, inner_zero_left] at this
    exact lt_irrefl _ this
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hconv : Convex ℝ {y : Plane | ⟪u, y - x⟫_ℝ < δ * ‖u‖} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [mem_setOf_eq] at hy₁ hy₂ ⊢
    have : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
      calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a • x + b • x) := by rw [← add_smul, hab, one_smul]
        _ = a • (y₁ - x) + b • (y₂ - x) := by rw [smul_sub, smul_sub]; abel
    rw [this, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact convex_combo_lt ha hb hab hy₁ hy₂
  have hsub : convexHull ℝ A ⊆ {y : Plane | ⟪u, y - x⟫_ℝ < δ * ‖u‖} :=
    convexHull_min (fun a ha => hcon a ha) hconv
  have hz : x + (δ / ‖u‖) • u ∈ Metric.closedBall x δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hun.ne']
  have h := hsub (hx hz)
  simp only [mem_setOf_eq, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have : δ / ‖u‖ * ‖u‖ ^ 2 = δ * ‖u‖ := by field_simp
  linarith

lemma norm_perp (x : Plane) : ‖perp x‖ = ‖x‖ := by
  have : ‖perp x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_coord, norm_sq_eq_coord]; simp only [perp, pt_zero, pt_one]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- **Key step**: if `B(x, δ) ⊆ conv(A)`, `‖a - x‖ ≤ D` on `A`, and every flat-cone basis has
`(1 + ⟨w_p, v_p⟩) D² < δ² (1 - ⟨w_p, v_p⟩)`, then `x ∈ int(𝒫(A))` (Theorem 2.1). -/
lemma mem_interior_paretoHull {φ : PlanarNorm} {A : Set Plane} (hA : IsCompact A) {x : Plane} {δ D : ℝ}
    (hδ : 0 < δ) (hx : Metric.closedBall x δ ⊆ convexHull ℝ A) (hD : ∀ a ∈ A, ‖a - x‖ ≤ D)
    (hcone : ∀ p ∈ φ.cornerSet,
      (1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ) * D ^ 2 < δ ^ 2 * (1 - ⟪φ.flatW p, φ.flatV p⟫_ℝ)) :
    x ∈ interior (paretoHull φ A) := by
  rw [((thm21 φ A hA).1 x)]
  refine ⟨fun p hp => ?_, fun q _ => ?_⟩
  · obtain ⟨hw, hv, -, -⟩ := φ.isFlatConeBasis_flatW_flatV hp
    set w := φ.flatW p
    set v := φ.flatV p
    obtain ⟨a, ha, hge⟩ := exists_inner_ge hδ hx (perp (w - v))
    have hyD := hD a ha
    have hsum : cross w (a - x) + cross (a - x) v = ⟪perp (w - v), a - x⟫_ℝ := by
      simp only [cross, inner_eq_coord, perp, pt_zero, pt_one, PiLp.sub_apply]; ring
    have hdiff : |cross w (a - x) - cross (a - x) v| ≤ ‖w + v‖ * D := by
      have e : cross w (a - x) - cross (a - x) v = ⟪perp (w + v), a - x⟫_ℝ := by
        simp only [cross, inner_eq_coord, perp, pt_zero, pt_one, PiLp.sub_apply, PiLp.add_apply]; ring
      rw [e]
      calc |⟪perp (w + v), a - x⟫_ℝ| ≤ ‖perp (w + v)‖ * ‖a - x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖w + v‖ * D := by rw [norm_perp]; exact mul_le_mul_of_nonneg_left hyD (norm_nonneg _)
    have hwv1 : ‖w + v‖ ^ 2 = 2 + 2 * ⟪w, v⟫_ℝ := by rw [norm_add_sq_real, hw, hv]; ring
    have hwv2 : ‖w - v‖ ^ 2 = 2 - 2 * ⟪w, v⟫_ℝ := by rw [norm_sub_sq_real, hw, hv]; ring
    have hlt : ‖w + v‖ * D < δ * ‖w - v‖ := by
      have hc := hcone p hp
      have hD0 : 0 ≤ D := (norm_nonneg _).trans hyD
      have hsq : (‖w + v‖ * D) ^ 2 < (δ * ‖w - v‖) ^ 2 := by
        rw [mul_pow, mul_pow, hwv1, hwv2]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    rw [norm_perp] at hge
    have h1 : 0 < cross w (a - x) := by
      have := (abs_le.mp hdiff).1; linarith
    have h2 : 0 < cross (a - x) v := by
      have := (abs_le.mp hdiff).2; linarith
    refine Set.nonempty_iff_ne_empty.mp ⟨a, ha, ?_⟩
    exact Set.mem_vadd_set.mpr ⟨a - x, PlanarNorm.mem_interior_flatCone hp h1 h2, by
      simp only [vadd_eq_add, add_sub_cancel]⟩
  · obtain ⟨a, ha, hge⟩ := exists_inner_ge hδ hx (perp q)
    refine Set.nonempty_iff_ne_empty.mp ⟨a, ha, Set.mem_vadd_set.mpr ⟨a - x, ?_, by
      simp only [vadd_eq_add, add_sub_cancel]⟩⟩
    by_cases hq : perp q = 0
    · rw [hq]
      have : halfspace 0 = Set.univ := by ext z; simp [halfspace]
      rw [this, interior_univ]; exact Set.mem_univ _
    · have hpos : 0 < ⟪perp q, a - x⟫_ℝ := lt_of_lt_of_le (mul_pos hδ (norm_pos_iff.mpr hq)) hge
      have hopen : IsOpen {z : Plane | 0 < ⟪perp q, z⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
      exact interior_maximal (t := {z : Plane | 0 < ⟪perp q, z⟫_ℝ}) (fun z hz => le_of_lt (show (0 : ℝ) < ⟪perp q, z⟫_ℝ from hz)) hopen hpos

end Thm82

open Thm82 in
/-- **Theorem 8.2** (`theorem:convergence-to-convex-hull`): for
each finite `A ⊆ ℝ²`, `int(B_δ^-(conv(A))) ⊆ int(𝒫_k(A)) ⊆ int(conv(A))` for `k ≥ k₀(A, δ)`, and
`∂𝒫_k(A) ∩ A = ∂conv(A) ∩ A` for `k` large, for every norm `φ_k` whose unit ball is a regular `k`-gon.
Deduced from Theorem 2.1 (`thm21`), as the paper indicates; unconditional. -/
theorem thm82 : Thm82ConvexHullStmt := by
  intro A hA
  have hAc : IsCompact A := hA.isCompact
  obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le.mp hA.isBounded)
  set D : ℝ := 2 * |M| + 1 with hDdef
  have hD0 : 0 < D := by positivity
  have hconvM : convexHull ℝ A ⊆ Metric.closedBall 0 |M| :=
    convexHull_min (fun a ha => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hM a ha).trans (le_abs_self M))
      (convex_closedBall 0 |M|)
  have hD : ∀ x ∈ convexHull ℝ A, ∀ a ∈ A, ‖a - x‖ ≤ D := by
    intro x hx a ha
    have h1 := hconvM hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    calc ‖a - x‖ ≤ ‖a‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ |M| + |M| := add_le_add ((hM a ha).trans (le_abs_self M)) h1
      _ ≤ D := by rw [hDdef]; linarith
  -- the key inclusion `B_δ^-(conv(A)) ⊆ int(𝒫_k(A))` for `k ≥ k₀(δ)`
  have key : ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ φ : PlanarNorm, φ.IsRegularPolygonBall k →
      innerNbhd δ (convexHull ℝ A) ⊆ interior (paretoHull φ A) := by
    intro δ hδ
    refine ⟨⌈2 * Real.pi ^ 2 * (D ^ 2 + δ ^ 2) / δ ^ 2⌉₊ + 4, fun k hk φ hφ x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := hx
    have hk4 : (4 : ℝ) ≤ k := by
      have : (4 : ℕ) ≤ k := le_trans (Nat.le_add_left 4 _) hk
      exact_mod_cast this
    have hkpos : (0 : ℝ) < k := by linarith
    have hkbig : 2 * Real.pi ^ 2 * (D ^ 2 + δ ^ 2) / δ ^ 2 ≤ k := by
      have h1 := Nat.le_ceil (2 * Real.pi ^ 2 * (D ^ 2 + δ ^ 2) / δ ^ 2)
      have h2 : ((⌈2 * Real.pi ^ 2 * (D ^ 2 + δ ^ 2) / δ ^ 2⌉₊ : ℕ) : ℝ) ≤ k := by
        exact_mod_cast le_trans (Nat.le_add_right _ 4) hk
      linarith
    obtain ⟨r, hr, hin, hout⟩ := PlanarNorm.regularPolygonBall_radii (by exact_mod_cast hkpos) hφ
    -- `cos(π/k) ≥ cos(π/4)`, so `r² ≤ 2 (r cos(π/k))²`
    have hpik : Real.pi / k ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk4
    have hpik0 : 0 ≤ Real.pi / k := by positivity
    have hcos4 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / k) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hpik0 (by linarith [Real.pi_pos]) hpik
    rw [Real.cos_pi_div_four] at hcos4
    have hcpos : 0 < Real.cos (Real.pi / k) :=
      lt_of_lt_of_le (by positivity) hcos4
    have hcos2 : 1 / 2 ≤ Real.cos (Real.pi / k) ^ 2 := by
      have hs : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [← hs]
      exact pow_le_pow_left₀ (by positivity) hcos4 2
    have hρ : 0 < r * Real.cos (Real.pi / k) := mul_pos hr hcpos
    have hR2 : r ^ 2 ≤ 2 * (r * Real.cos (Real.pi / k)) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg r]
    -- `2 (r² - ρ²)/r² = 2 sin²(π/k) ≤ 2 (π/k)²`
    have hsin : 2 * (r ^ 2 - (r * Real.cos (Real.pi / k)) ^ 2) / r ^ 2 ≤ 2 * (Real.pi / k) ^ 2 := by
      have e : 2 * (r ^ 2 - (r * Real.cos (Real.pi / k)) ^ 2) / r ^ 2 = 2 * Real.sin (Real.pi / k) ^ 2 := by
        have := hr.ne'
        rw [Real.sin_sq]; field_simp
      rw [e]
      have h1 := Real.sin_le hpik0
      have h2 := Real.sin_nonneg_of_nonneg_of_le_pi hpik0 (by linarith [Real.pi_pos])
      nlinarith
    have hε1 : 2 * (Real.pi / k) ^ 2 ≤ 1 := by
      have hpi2 : 2 * Real.pi ^ 2 ≤ k := by
        have : 2 * Real.pi ^ 2 ≤ 2 * Real.pi ^ 2 * (D ^ 2 + δ ^ 2) / δ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg (sq_nonneg Real.pi) (sq_nonneg D)]
        linarith
      rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]
      nlinarith
    have hεD : 2 * (Real.pi / k) ^ 2 * D ^ 2 < δ ^ 2 := by
      rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : 2 * Real.pi ^ 2 * (D ^ 2 + δ ^ 2) ≤ k * δ ^ 2 := by
        rwa [div_le_iff₀ (by positivity)] at hkbig
      have hpi : 0 < Real.pi ^ 2 := by positivity
      have hkk : (k : ℝ) * δ ^ 2 ≤ (k : ℝ) ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ)
      nlinarith [mul_pos hpi (pow_pos hδ 2)]
    refine mem_interior_paretoHull hAc hδ hx2 (hD x hx1) fun p hp => ?_
    have hb := φ.isFlatConeBasis_flatW_flatV hp
    have hc := PlanarNorm.one_add_inner_le hρ hR2 hin hout hb
    have hc' : 1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ ≤ 2 * (Real.pi / k) ^ 2 := hc.trans hsin
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
    have hfac : 1 ≤ 1 - ⟪φ.flatW p, φ.flatV p⟫_ℝ := by linarith
    calc (1 + ⟪φ.flatW p, φ.flatV p⟫_ℝ) * D ^ 2 ≤ 2 * (Real.pi / k) ^ 2 * D ^ 2 :=
          mul_le_mul_of_nonneg_right hc' hD2
      _ < δ ^ 2 := hεD
      _ ≤ δ ^ 2 * (1 - ⟪φ.flatW p, φ.flatV p⟫_ℝ) := by nlinarith [sq_nonneg δ]
  refine ⟨⟨1, one_pos, fun δ hδ _ => ?_⟩, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := key δ hδ
    exact ⟨k₀, fun k hk φ hφ => ⟨interior_subset.trans (hk₀ k hk φ hφ),
      interior_mono (Durier.paretoHull_subset_convexHull φ hAc)⟩⟩
  · -- a uniform `δ` for the finitely many points of `A ∩ int(conv(A))`
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a ∈ A ∩ interior (convexHull ℝ A),
        Metric.closedBall a (2 * δ) ⊆ convexHull ℝ A := by
      refine (Filter.eventually_all_finite (hA.subset Set.inter_subset_left)).mpr fun a ha => ?_
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha.2
      filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ
      intro y hy
      apply interior_subset
      apply hball
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hy
      linarith [hδ.2]
    obtain ⟨δ, hδA, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨k₀, hk₀⟩ := key δ hδpos
    refine ⟨k₀, fun k hk φ hφ => ?_⟩
    have hint : ∀ a ∈ A, a ∈ interior (convexHull ℝ A) → a ∈ interior (paretoHull φ A) := by
      intro a ha hai
      apply hk₀ k hk φ hφ
      show _ ∧ _
      refine ⟨interior_subset hai, fun y hy => hδA a ⟨ha, hai⟩ ?_⟩
      rw [Metric.mem_closedBall] at hy ⊢
      linarith
    have hAP : A ⊆ paretoHull φ A := fun a ha y hya =>
      ⟨a, ha, by rw [sub_self, map_zero]; exact φ.apply_pos (sub_ne_zero.mpr hya.symm)⟩
    ext a
    simp only [frontier, Set.mem_sdiff, Set.mem_inter_iff]
    constructor
    · rintro ⟨haf, ha⟩
      refine ⟨⟨subset_closure (subset_convexHull ℝ A ha), fun hai => ?_⟩, ha⟩
      exact haf.2 (hint a ha hai)
    · rintro ⟨haf, ha⟩
      refine ⟨⟨subset_closure (hAP ha), fun hai => ?_⟩, ha⟩
      exact haf.2 (interior_mono (Durier.paretoHull_subset_convexHull φ hAc) hai)

end ParetoPeeling
