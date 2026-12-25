import ParetoPeeling.Defs.Pareto
import ParetoPeeling.Infra.NormGeometry

/-! # Basic properties of Pareto hulls, Pareto hull peeling and the height function

Shared infrastructure for Sections 2-7 of the paper, on top of the definitions of
`ParetoPeeling.Defs.Pareto` (`paretoHull`, `peel`, `height`, `heightReal`, `rescaledHeight`).

* Halfspaces: `interior_halfspace` (`int(H_q) = {⟨q, ·⟩ > 0}` for `q ≠ 0`), `halfspace_smul_of_pos`, `perp_smul`,
  `perp_pt_eq`, `mem_vadd_set_iff_sub_mem`, `exists_pos_add_smul_mem_of_mem_interior`.
* Convex cones: `IsConvexCone.add_mem`, `IsConvexCone.add_mem_interior`, `IsConvexCone.mem_vadd_interior_trans`
  (`x + int(Q) ∋ z`, `z + int(Q) ∋ z'` give `z' ∈ x + int(Q)`, the step `int(Q) + int(Q) ⊆ int(Q)` of the proof of
  Proposition 2.1), and `isConvexCone_flatCone` (the flat cones `Q_p`).
* Pareto hull: the domination criterion `not_mem_paretoHull_of_forall_le` (the negation of the definition),
  boundedness `isBounded_paretoHull`, and `exists_not_mem_interior_paretoHull`: a finite nonempty
  `B ⊆ ℝ²` is never contained in `int(𝒫(B))`. Monotonicity (`eq:monotonicity`) and `A ⊆ 𝒫(A)` are
  `paretoHull_mono` and `subset_paretoHull` of `ParetoPeeling.Defs.Pareto`.
* Peeling and height: `interior_peel_antitone` (`int(E_{k+1}) ⊆ int(E_k)`), the level-set characterization
  `mem_interior_peel_iff_le_height` (`x ∈ int(E_k(A))` iff `k ≤ u_A(x)`, `k ≥ 1`; this is the identity
  `u_A = k` on `A_k \ A_{k+1}` in the form used in the proof of Proposition 2.1),
  `height_eq_zero_of_not_mem_interior` (`u_A = 0` off `int(𝒫(A))`), and the bound
  `height_le_ncard` (`u_A ≤ #A` for finite `A`).
* Real and rescaled heights: `heightReal_nonneg`, `natCast_toNat_height` (no junk value for finite `A`),
  `heightReal_le_ncard`, `rescaledHeight_nonneg`.
* Translation covariance: `paretoHull_vadd`, `peel_vadd`, `height_vadd`, `heightReal_vadd`, `rescaledHeight_vadd`.

**Two remarks on the paper's definition.** `𝒫(A)` is the set of *strictly* efficient points
(`x ∈ 𝒫(A)` iff no `y ≠ x` has `φ(a - y) ≤ φ(a - x)` for all `a ∈ A`). For `φ = ℓ¹` and
`A = {(0, 0), (1, 1)}` one gets `𝒫(A) = A`, not the square `[0, 1]²` (which is the set of efficient points):
`y = (0.6, 0.4)` ties with `x = (0.5, 0.5)` for both points of `A`. Closedness of `𝒫(A)` for finite `A` is not
proved here (it is not used: the paper only uses the interiors `int(E_k(A))`).

**The bound `u_A ≤ #A`.** The paper does not state it; it is implicit in "`u_A(x) = k` if `x ∈ A_k \ A_{k+1}`".
It follows from: each peel removes a point of `A_k` from the interior,
`A_{k+1} ⊊ A_k` if `A_k ≠ ∅` (`ncard_inter_interior_peel_succ_lt`). This is proved here directly from the
definition (`exists_not_mem_interior_paretoHull`), without Theorem 2.1: if `c ∈ B` maximizes the second
coordinate, `η` is a norming functional of `e₁ = (1, 0)` (`φ*(η) ≤ 1`, `⟨η, e₁⟩ = φ(e₁)`) and `d = η^⊥`, then
`c` dominates every point `c + t d`, `t > 0`.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-! ### Halfspaces, perpendiculars, translates -/

/-- `z ∈ x + S` iff `z - x ∈ S`. -/
lemma mem_vadd_set_iff_sub_mem {S : Set Plane} {x z : Plane} : z ∈ x +ᵥ S ↔ z - x ∈ S := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

/-- From an interior point `x` of `S`, every direction `d` enters `S`: `x + t d ∈ S` for some `t > 0`. -/
lemma exists_pos_add_smul_mem_of_mem_interior {S : Set Plane} {x : Plane} (hx : x ∈ interior S)
    (d : Plane) : ∃ t : ℝ, 0 < t ∧ x + t • d ∈ S := by
  have hcont : Continuous fun t : ℝ => x + t • d := by fun_prop
  have hmem : (fun t : ℝ => x + t • d) ⁻¹' interior S ∈ nhds (0 : ℝ) :=
    (isOpen_interior.preimage hcont).mem_nhds (by simpa using hx)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hmem' : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  exact ⟨ε / 2, by positivity, interior_subset (hball hmem')⟩

/-- The interior of the halfspace `H_q = {⟨q, ·⟩ ≥ 0}` is the open halfspace `{⟨q, ·⟩ > 0}`, for `q ≠ 0`. -/
lemma interior_halfspace {q : Plane} (hq : q ≠ 0) : interior (halfspace q) = {z | 0 < ⟪q, z⟫_ℝ} := by
  ext z
  constructor
  · intro hz
    obtain ⟨t, ht, hmem⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-q)
    have hz0 : 0 ≤ ⟪q, z⟫_ℝ := (interior_subset hz : z ∈ halfspace q)
    have hq2 : 0 < ⟪q, q⟫_ℝ := real_inner_self_pos.mpr hq
    simp only [halfspace, Set.mem_setOf_eq, inner_add_right, inner_smul_right, inner_neg_right] at hmem
    show 0 < ⟪q, z⟫_ℝ
    nlinarith
  · intro hz
    have hsub : {w : Plane | 0 < ⟪q, w⟫_ℝ} ⊆ halfspace q := fun w (hw : 0 < ⟪q, w⟫_ℝ) =>
      (le_of_lt hw : 0 ≤ ⟪q, w⟫_ℝ)
    exact interior_maximal hsub (isOpen_lt continuous_const (by fun_prop)) hz

/-- `H_{a q} = H_q` for `a > 0`. -/
lemma halfspace_smul_of_pos {a : ℝ} (ha : 0 < a) (q : Plane) : halfspace (a • q) = halfspace q := by
  ext z
  simp only [halfspace, Set.mem_setOf_eq, inner_smul_left, RCLike.conj_to_real]
  constructor
  · intro h; exact nonneg_of_mul_nonneg_right (by linarith) ha
  · intro h; positivity

/-- `(c x)^⊥ = c x^⊥`. -/
lemma perp_smul (c : ℝ) (x : Plane) : perp (c • x) = c • perp x := by
  rw [plane_ext_iff]
  simp

/-- Every vector is a perpendicular: `x = (x₂, -x₁)^⊥`. -/
lemma perp_pt_eq (x : Plane) : perp (pt (x 1) (-x 0)) = x := by
  rw [plane_ext_iff]
  simp

/-! ### Convex cones -/

/-- A convex cone is closed under addition. -/
lemma IsConvexCone.add_mem {Q : Set Plane} (hQ : IsConvexCone Q) {x y : Plane} (hx : x ∈ Q) (hy : y ∈ Q) :
    x + y ∈ Q := by
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Q :=
    hQ.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := hQ.2.2 2 (by norm_num) _ hmid
  rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    one_smul] at h2

/-- For a convex cone `Q`, `Q + int(Q) ⊆ int(Q)`. -/
lemma IsConvexCone.add_mem_interior {Q : Set Plane} (hQ : IsConvexCone Q) {x y : Plane} (hx : x ∈ Q)
    (hy : y ∈ interior Q) : x + y ∈ interior Q := by
  have hsub : x +ᵥ interior Q ⊆ Q := by
    rintro _ ⟨z, hz, rfl⟩
    exact hQ.add_mem hx (interior_subset hz)
  exact interior_maximal hsub (isOpen_interior.vadd x) ⟨y, hy, rfl⟩

/-- For a convex cone `Q`, `z ∈ x + int(Q)` and `z' ∈ z + int(Q)` give `z' ∈ x + int(Q)`: the step
`int(Q) + int(Q) ⊆ int(Q)` of the proof of Proposition 2.1. -/
lemma IsConvexCone.mem_vadd_interior_trans {Q : Set Plane} (hQ : IsConvexCone Q) {x z z' : Plane}
    (hz : z ∈ x +ᵥ interior Q) (hz' : z' ∈ z +ᵥ interior Q) : z' ∈ x +ᵥ interior Q := by
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hz'
  exact ⟨a + b, hQ.add_mem_interior (interior_subset ha) hb, by simp [vadd_eq_add, add_assoc]⟩

/-- The flat cone `Q_p = {a w_p + b v_p | a, b ≥ 0}` (eq. `eq:normball-flat-cones`) is a convex cone,
for every `p`. -/
lemma isConvexCone_flatCone (φ : PlanarNorm) (p : Plane) : IsConvexCone (φ.flatCone p) := by
  refine ⟨?_, ⟨0, 0, le_rfl, le_rfl, by simp⟩, ?_⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ s t hs ht _
    refine ⟨s * a + t * a', s * b + t * b', by positivity, by positivity, ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    abel
  · rintro c hc _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨c * a, c * b, by positivity, by positivity, by simp [smul_add, smul_smul]⟩

/-! ### The Pareto hull -/

variable (φ : PlanarNorm)

/-- The **domination criterion** (negation of the definition of `𝒫(A)`): if `y ≠ x` and
`φ(a - y) ≤ φ(a - x)` for every `a ∈ A`, then `x ∉ 𝒫(A)`. -/
lemma not_mem_paretoHull_of_forall_le {A : Set Plane} {x y : Plane} (hyx : y ≠ x)
    (h : ∀ a ∈ A, φ (a - y) ≤ φ (a - x)) : x ∉ paretoHull φ A := by
  intro hx
  obtain ⟨a, ha, hlt⟩ := hx y hyx
  exact (h a ha).not_gt hlt

/-- For every `c`, every `x ∈ 𝒫(A) \ {c}` is strictly closer than `c` to some `a ∈ A`:
`φ(a - x) < φ(a - c)` (compare `x` with the midpoint `(x + c)/2`). -/
lemma paretoHull_subset_insert (A : Set Plane) (c : Plane) :
    paretoHull φ A ⊆ insert c {x | ∃ a ∈ A, φ (a - x) < φ (a - c)} := by
  intro x hx
  by_cases hxc : x = c
  · exact Or.inl hxc
  right
  set y : Plane := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • c with hy
  have hyx : y ≠ x := by
    intro h
    apply hxc
    have h2 : y - x = (1 / 2 : ℝ) • (c - x) := by rw [hy]; module
    rw [h, sub_self] at h2
    have h3 := (smul_eq_zero.mp h2.symm).resolve_left (by norm_num)
    exact (sub_eq_zero.mp h3).symm
  obtain ⟨a, ha, hlt⟩ := hx y hyx
  refine ⟨a, ha, ?_⟩
  have hay : a - y = (1 / 2 : ℝ) • (a - x) + (1 / 2 : ℝ) • (a - c) := by rw [hy]; module
  have hle : φ (a - y) ≤ 1 / 2 * φ (a - x) + 1 / 2 * φ (a - c) := by
    rw [hay]
    refine (map_add_le_add φ.toSeminorm _ _).trans ?_
    simp only [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_rfl
  linarith

/-- The Pareto hull of a bounded set is bounded. -/
lemma isBounded_paretoHull {A : Set Plane} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (paretoHull φ A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  obtain ⟨C, hC0, hC⟩ := φ.exists_le_mul_norm
  obtain ⟨κ, hκ, hκle⟩ := φ.exists_pos_mul_norm_le
  refine (Bornology.IsBounded.insert ?_ c).subset (paretoHull_subset_insert φ A c)
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := R + C * (2 * R) / κ)).subset ?_
  rintro x ⟨a, ha, hlt⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : κ * ‖a - x‖ ≤ C * (2 * R) := by
    refine (hκle _).trans (hlt.le.trans ((hC _).trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc ‖a - c‖ ≤ ‖a‖ + ‖c‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hR a ha, hR c hc]
  have h2 : ‖a - x‖ ≤ C * (2 * R) / κ := by rw [le_div_iff₀ hκ]; linarith
  calc ‖x‖ = ‖a - (a - x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖a‖ + ‖a - x‖ := norm_sub_le _ _
    _ ≤ R + C * (2 * R) / κ := by linarith [hR a ha]

/-- `|⟨η, z⟩| ≤ φ(z)` when `φ*(η) ≤ 1`. -/
lemma abs_inner_le_of_dualNorm_le_one {η : Plane} (hη : φ.dualNorm η ≤ 1) (z : Plane) :
    |⟪η, z⟫_ℝ| ≤ φ z := by
  have hle : ∀ w, ⟪η, w⟫_ℝ ≤ φ w := fun w =>
    (φ.inner_le_dualNorm_mul η w).trans (mul_le_of_le_one_left (apply_nonneg φ.toSeminorm w) hη)
  refine abs_le.mpr ⟨?_, hle z⟩
  have := hle (-z)
  rw [inner_neg_right, show φ (-z) = φ z from map_neg_eq_map φ.toSeminorm z] at this
  linarith

/-- **Each peel removes a point.** A finite nonempty `B ⊆ ℝ²` is not contained in `int(𝒫(B))`: the point
`c ∈ B` maximizing the second coordinate dominates the points `c + t η^⊥`, `t > 0`, where `η` is a norming
functional of `e₁ = (1, 0)`. -/
theorem exists_not_mem_interior_paretoHull {B : Set Plane} (hB : B.Finite) (hne : B.Nonempty) :
    ∃ c ∈ B, c ∉ interior (paretoHull φ B) := by
  obtain ⟨c, hcB, hcmax⟩ := Set.exists_max_image B (fun z : Plane => z 1) hB hne
  refine ⟨c, hcB, ?_⟩
  obtain ⟨η, hη1, hηe⟩ := φ.exists_dualNorm_le_one_inner_eq (pt 1 0)
  have he : 0 < φ (pt 1 0) := φ.apply_pos pt_one_zero_ne_zero
  have hη0 : ⟪η, pt 1 0⟫_ℝ = η 0 := by simp [inner_eq_coord]
  set d : Plane := perp η with hd
  have hd1 : d 1 = η 0 := by simp [hd, perp]
  have hηd : ⟪η, d⟫_ℝ = 0 := by simp [hd, perp, inner_eq_coord]; ring
  have hdpos : 0 < d 1 := by rw [hd1, ← hη0, hηe]; exact he
  have hd0 : d ≠ 0 := fun h => by simp [h] at hdpos
  -- key monotonicity: `φ(w) ≤ φ(w + t d)` when `w₂ ≥ 0`, `t ≥ 0`
  have key : ∀ w : Plane, 0 ≤ w 1 → ∀ t : ℝ, 0 ≤ t → φ w ≤ φ (w + t • d) := by
    intro w hw t ht
    set β : ℝ := w 1 / d 1 with hβ
    have hβ0 : 0 ≤ β := div_nonneg hw hdpos.le
    set u : Plane := w - β • d with hu
    have hu1 : u 1 = 0 := by
      simp only [hu, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hβ]
      field_simp
      ring
    have hue : u = u 0 • pt 1 0 := by
      rw [plane_ext_iff]
      simp [hu1]
    have hφu : φ u = |⟪η, u⟫_ℝ| := by
      conv_lhs => rw [hue]
      conv_rhs => rw [hue]
      rw [map_smul_eq_mul, inner_smul_right, hηe, Real.norm_eq_abs, abs_mul, abs_of_pos he]
    have hinner : ⟪η, w + t • d⟫_ℝ = ⟪η, u⟫_ℝ := by
      simp only [hu, inner_add_right, inner_sub_right, inner_smul_right, hηd]
      ring
    have hu_le : φ u ≤ φ (w + t • d) := by
      rw [hφu, ← hinner]
      exact abs_inner_le_of_dualNorm_le_one φ hη1 _
    rcases (add_nonneg hβ0 ht).eq_or_lt with hs | hs
    · have ht0 : t = 0 := by linarith
      simp [ht0]
    set s := β + t with hsdef
    have hcomb : w = (t / s) • u + (β / s) • (w + t • d) := by
      rw [plane_ext_iff]
      simp only [hu, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      constructor <;> field_simp <;> ring
    calc φ w = φ ((t / s) • u + (β / s) • (w + t • d)) := by rw [← hcomb]
      _ ≤ t / s * φ u + β / s * φ (w + t • d) := by
          refine (map_add_le_add φ.toSeminorm _ _).trans ?_
          simp only [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht hs.le),
            abs_of_nonneg (div_nonneg hβ0 hs.le)]
          exact le_rfl
      _ ≤ t / s * φ (w + t • d) + β / s * φ (w + t • d) := by
          gcongr
      _ = φ (w + t • d) := by rw [← add_mul, ← add_div, add_comm t β, div_self hs.ne', one_mul]
  -- `c` dominates `c + t d` for every `t > 0`
  have hdom : ∀ t : ℝ, 0 < t → c + t • d ∉ paretoHull φ B := by
    intro t ht
    refine not_mem_paretoHull_of_forall_le φ (y := c) ?_ ?_
    · intro h
      have : t • d = 0 := by
        have := congrArg (fun z => z - c) h
        simpa using this.symm
      exact hd0 ((smul_eq_zero.mp this).resolve_left ht.ne')
    · intro a ha
      have h1 : φ (a - c) = φ (c - a) := by
        rw [← map_neg_eq_map φ.toSeminorm, neg_sub]
      have h2 : φ (a - (c + t • d)) = φ (c - a + t • d) := by
        rw [← map_neg_eq_map φ.toSeminorm]
        congr 1
        abel
      rw [h1, h2]
      refine key _ ?_ t ht.le
      simp only [PiLp.sub_apply, sub_nonneg]
      exact hcmax a ha
  intro hc
  obtain ⟨t, ht, hmem⟩ := exists_pos_add_smul_mem_of_mem_interior hc d
  exact hdom t ht hmem

/-! ### Pareto hull peeling and the height function -/

variable {φ}

/-- The interiors of the peeling are nested: `int(E_{k+1}(A)) ⊆ int(E_k(A))`. -/
lemma interior_peel_antitone (A : Set Plane) : Antitone fun k => interior (peel φ A k) :=
  fun _ _ h => interior_mono (peel_antitone φ A h)

/-- `A_0 = A ∩ int(E_0) = A` with the convention `E_0 = ℝ²` (`A_0 = A`). -/
@[simp] lemma inter_interior_peel_zero (A : Set Plane) : A ∩ interior (peel φ A 0) = A := by
  simp

/-- **Level sets of the height function**: for `k ≥ 1`, `x ∈ int(E_k(A))` iff `k ≤ u_A(x)` (the sets
`int(E_k(A))` are nested, so `{k ≥ 1 | x ∈ int(E_k(A))}` is an initial segment of `{1, 2, ...}`). -/
theorem mem_interior_peel_iff_le_height (A : Set Plane) (x : Plane) {k : ℕ} (hk : 1 ≤ k) :
    x ∈ interior (peel φ A k) ↔ (k : ℕ∞) ≤ height φ A x := by
  set S : Set ℕ := {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)} with hS
  have hdown : ∀ i j, 1 ≤ i → i ≤ j → j ∈ S → i ∈ S :=
    fun i j hi hij hj => ⟨hi, interior_peel_antitone A hij hj.2⟩
  have hIcc : ∀ n : ℕ, (Set.Icc 1 n).encard = n := by
    intro n
    rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]
  have hIco : ∀ n : ℕ, (Set.Ico 1 n).encard = (n - 1 : ℕ) := by
    intro n
    rw [← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]
  show x ∈ interior (peel φ A k) ↔ (k : ℕ∞) ≤ S.encard
  constructor
  · intro hx
    rw [← hIcc k]
    exact Set.encard_le_encard fun i hi => hdown i k hi.1 hi.2 ⟨hk, hx⟩
  · intro hle
    by_contra hx
    have hsub : S ⊆ Set.Ico 1 k := by
      intro j hj
      refine ⟨hj.1, lt_of_not_ge fun hkj => hx (hdown k j hk hkj hj).2⟩
    have h1 := (hle.trans (Set.encard_le_encard hsub)).trans_eq (hIco k)
    have h2 : ((k - 1 : ℕ) : ℕ∞) < k := by exact_mod_cast Nat.sub_lt hk one_pos
    exact absurd h1 (not_le.mpr h2)

/-- `x ∈ int(𝒫(A))` iff `u_A(x) ≥ 1`. -/
lemma mem_interior_paretoHull_iff_one_le_height (A : Set Plane) (x : Plane) :
    x ∈ interior (paretoHull φ A) ↔ 1 ≤ height φ A x := by
  rw [← peel_one φ A, mem_interior_peel_iff_le_height A x le_rfl, Nat.cast_one]

/-- The height function vanishes off `int(𝒫(A))`. -/
lemma height_eq_zero_of_not_mem_interior {A : Set Plane} {x : Plane}
    (hx : x ∉ interior (paretoHull φ A)) : height φ A x = 0 := by
  rw [mem_interior_paretoHull_iff_one_le_height, not_le, Order.lt_one_iff] at hx
  exact hx

/-- If `x ∈ int(E_{j+1}(A))` then `A_j = A ∩ int(E_j(A)) ≠ ∅` (since `𝒫(∅) = ∅`). -/
lemma nonempty_inter_interior_peel_of_mem {A : Set Plane} {x : Plane} {j : ℕ}
    (hx : x ∈ interior (peel φ A (j + 1))) : (A ∩ interior (peel φ A j)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  rw [peel_succ, h, paretoHull_empty, interior_empty] at hx
  exact hx

/-- **Each peel removes a point** of `A_j = A ∩ int(E_j(A))` from the interior: for finite `A` with
`A_j ≠ ∅`, `#A_{j+1} < #A_j`. -/
theorem ncard_inter_interior_peel_succ_lt {A : Set Plane} (hA : A.Finite) {j : ℕ}
    (hne : (A ∩ interior (peel φ A j)).Nonempty) :
    (A ∩ interior (peel φ A (j + 1))).ncard < (A ∩ interior (peel φ A j)).ncard := by
  refine Set.ncard_lt_ncard ?_ (hA.subset Set.inter_subset_left)
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_inter_right A
    (interior_peel_antitone A (Nat.le_succ j)), ?_⟩
  obtain ⟨c, hc, hcint⟩ := exists_not_mem_interior_paretoHull φ (hA.subset Set.inter_subset_left) hne
  intro h
  rw [← h, peel_succ] at hc
  exact hcint hc.2

/-- If `x ∈ int(E_k(A))` for a finite `A`, then `k ≤ #A`. -/
theorem le_ncard_of_mem_interior_peel {A : Set Plane} (hA : A.Finite) {x : Plane} {k : ℕ}
    (hx : x ∈ interior (peel φ A k)) : k ≤ A.ncard := by
  have hind : ∀ j ≤ k, (A ∩ interior (peel φ A j)).ncard + j ≤ A.ncard := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hxj : x ∈ interior (peel φ A (j + 1)) := interior_peel_antitone A hj hx
      have hlt := ncard_inter_interior_peel_succ_lt hA (nonempty_inter_interior_peel_of_mem hxj)
      have := ih (Nat.le_of_succ_le hj)
      omega
  have := hind k le_rfl
  omega

/-- **`u_A ≤ #A`** for finite `A` (implicit in the paper). -/
theorem height_le_ncard {A : Set Plane} (hA : A.Finite) (x : Plane) : height φ A x ≤ A.ncard := by
  have hsub : {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)} ⊆ Set.Icc 1 A.ncard :=
    fun k hk => ⟨hk.1, le_ncard_of_mem_interior_peel hA hk.2⟩
  refine (Set.encard_le_encard hsub).trans_eq ?_
  rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- The height function of a finite set is finite. -/
lemma height_ne_top {A : Set Plane} (hA : A.Finite) (x : Plane) : height φ A x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.coe_ne_top _) (height_le_ncard hA x)

/-- For finite `A`, `heightReal φ A x` is the height `u_A(x)` itself: the junk value `ENat.toNat ⊤ = 0` is
not hit. -/
lemma natCast_toNat_height {A : Set Plane} (hA : A.Finite) (x : Plane) :
    ((height φ A x).toNat : ℕ∞) = height φ A x :=
  ENat.coe_toNat (height_ne_top hA x)

/-- The real height function is nonnegative. -/
lemma heightReal_nonneg (A : Set Plane) (x : Plane) : 0 ≤ heightReal φ A x := Nat.cast_nonneg _

/-- `u_A ≤ #A` for the real height function of a finite set. -/
lemma heightReal_le_ncard {A : Set Plane} (hA : A.Finite) (x : Plane) :
    heightReal φ A x ≤ A.ncard := by
  unfold heightReal
  have h := height_le_ncard (φ := φ) hA x
  rw [← natCast_toNat_height hA x, Nat.cast_le] at h
  exact_mod_cast h

/-- The real height function vanishes off `int(𝒫(A))`. -/
lemma heightReal_eq_zero_of_not_mem_interior {A : Set Plane} {x : Plane}
    (hx : x ∉ interior (paretoHull φ A)) : heightReal φ A x = 0 := by
  simp [heightReal, height_eq_zero_of_not_mem_interior hx]

/-- The rescaled height function `ū_n = n^{-1/2} u_n` is nonnegative. -/
lemma rescaledHeight_nonneg (n : ℕ) (A : Set Plane) (x : Plane) : 0 ≤ rescaledHeight φ n A x :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (heightReal_nonneg A x)

/-! ### Translation covariance -/

variable (φ)

/-- `v + x ∈ 𝒫(v + A)` iff `x ∈ 𝒫(A)`. -/
lemma vadd_mem_paretoHull_vadd_iff (v : Plane) (A : Set Plane) (x : Plane) :
    v + x ∈ paretoHull φ (v +ᵥ A) ↔ x ∈ paretoHull φ A := by
  constructor
  · intro h y hy
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := h (v + y) (by simpa using hy)
    refine ⟨a, ha, ?_⟩
    simpa [vadd_eq_add, add_sub_add_left_eq_sub] using hlt
  · intro h y hy
    obtain ⟨a, ha, hlt⟩ := h (y - v) (fun h' => hy (by rw [← h']; abel))
    refine ⟨v + a, ⟨a, ha, rfl⟩, ?_⟩
    have e1 : v + a - (v + x) = a - x := by abel
    have e2 : v + a - y = a - (y - v) := by abel
    rw [e1, e2]
    exact hlt

/-- Translation covariance of the Pareto hull: `𝒫(v + A) = v + 𝒫(A)`. -/
lemma paretoHull_vadd (v : Plane) (A : Set Plane) :
    paretoHull φ (v +ᵥ A) = v +ᵥ paretoHull φ A := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, ← vadd_mem_paretoHull_vadd_iff φ v A]
  simp [vadd_eq_add]

/-- Translation covariance of the peeling: `E_k(v + A) = v + E_k(A)`. -/
lemma peel_vadd (v : Plane) (A : Set Plane) (k : ℕ) : peel φ (v +ᵥ A) k = v +ᵥ peel φ A k := by
  induction k with
  | zero => simp
  | succ k ih => rw [peel_succ, peel_succ, ih, interior_vadd, ← Set.vadd_set_inter, paretoHull_vadd]

/-- Translation covariance of the height function: `u_{v + A}(v + x) = u_A(x)`. -/
lemma height_vadd (v : Plane) (A : Set Plane) (x : Plane) :
    height φ (v +ᵥ A) (v + x) = height φ A x := by
  simp only [height, peel_vadd, interior_vadd]
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  rw [← vadd_eq_add, Set.vadd_mem_vadd_set_iff]

/-- Translation covariance of the real height function. -/
lemma heightReal_vadd (v : Plane) (A : Set Plane) (x : Plane) :
    heightReal φ (v +ᵥ A) (v + x) = heightReal φ A x := by
  simp [heightReal, height_vadd]

/-- Translation covariance of the rescaled height function. -/
lemma rescaledHeight_vadd (n : ℕ) (v : Plane) (A : Set Plane) (x : Plane) :
    rescaledHeight φ n (v +ᵥ A) (v + x) = rescaledHeight φ n A x := by
  simp [rescaledHeight, heightReal_vadd]

end ParetoPeeling
