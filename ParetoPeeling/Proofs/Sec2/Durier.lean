import ParetoPeeling.Steps.Sec2.Thm21

/-! # Theorem 2.1 (`thm:cone_efficient`): the cone characterization of `int(𝒫(A))`, proved

Proofs of the steps of `ParetoPeeling.Steps.Sec2.Thm21` and

* `thm21 : Thm21DurierStmt` — Theorem 2.1, for every compact
  `A ⊆ ℝ²`, unconditionally;
* `cor22 : Cor22ThisseStmt` — Corollary 2.2 (cited there: Thisse-Ward-Wendell 1984), unconditionally:
  `𝒫(A) ⊆ conv(A)` for every norm and compact `A` (strict separation from the compact set `conv(A)`, compact by
  Carathéodory), and `conv(A) ⊆ 𝒫(A)` when `𝒩* = ∅` (every face of `{φ ≤ 1}` is a point). This proves the
  closed identity `𝒫(A) = conv(A)`, not only the identity of interiors derived in the paper.

The paper cites Theorem 2.1 (Durier-Michelot 1986, Remark 2.1 and Theorem 4.1; Durier 1987, Proposition 2.5).
The proof below uses only the convexity of `φ` and the duality `φ(z) = max {⟨n, z⟩ | φ*(n) ≤ 1}`.

**The key computation.** Let `φ*(n) ≤ 1`, `⟨n, e⟩ = φ(e)` (`e ∈ 𝒬_n`) and `⟨n, d⟩ = 0`, `e × d ≠ 0`. For every
`z`, at `β = (e × z)/(e × d)` the point `z - β d` lies on the line `ℝ e`, where `φ = |⟨n, ·⟩|`, so
`φ(z - β d) = |⟨n, z⟩| ≤ φ(z)` (`apply_sub_smul_eq_abs_inner`). By convexity of `t ↦ φ(z - t d)`:
* (descent) if `β > 0`, then `φ(z - t d) ≤ φ(z)` for `0 ≤ t ≤ β` (`apply_sub_smul_le`);
* (rigidity) if `β < 0` and `φ(z - t d) ≤ φ(z)` for some `t > 0`, then `φ(z) = |⟨n, z⟩|`, i.e. `±z ∈ 𝒬_n`
  (`apply_eq_abs_inner_of_le`).

**`⇒`.** If `A` is compact and `A ∩ (x + Q_p) = ∅` (`p ∈ 𝒩*`), descent with `n = p`, `d = p^⊥` and
`e ∈ {v_p, -w_p}` gives `t > 0` with `φ(a - x - t p^⊥) ≤ φ(a - x)` for all `a ∈ A`, so `x ∉ 𝒫(A)`
(`not_mem_paretoHull_of_flatCone`); same for an open halfplane through `x` missing `A`, with `n` a subgradient
of `φ` at the direction `u` of the boundary line and `d = -n^⊥` (`not_mem_paretoHull_of_halfplane`). Shifting
`x` slightly into `int(Q_p)` (resp. across the line) gives the steps.

**`⇐`, pointwise.** For `y ≠ x`, let `d = y - x` and `n ⊥ d` with `φ*(n) = 1`, oriented so that `d = κ n^⊥`,
`κ > 0`. If `n ∈ 𝒩*`, rigidity at a point `a ∈ A ∩ (x + int(Q_n))` (`e = v_n`) shows `φ(a - x) < φ(a - y)`.
Otherwise `{φ = 1} ∩ {⟨n, ·⟩ = 1}` is a single point `q`, and rigidity at a point of `A` in the open halfplane
`x + {q × · < 0}` (`e = q`) does the same. So the cone conditions and `MeetsOpenHalfplanes A x` give
`x ∈ 𝒫(A)` (`mem_paretoHull_of_cones`), for every `A`.

**`⇐`, interior.** Both conditions persist near `x`: for the halfplanes by compactness of the unit circle; for
the cones `Q_p`, by compactness of the closure `K` of `{(w_p, v_p) | p ∈ 𝒩*}`: near a point `(w, v) ∈ K` with
`w = -v`, the cones `int(Q_p)` contain a fixed open halfplane; near `(w, v)` with `w ≠ -v` all the
`(w_p, v_p)` belong to one `p` (the cones `int(𝒬_p)` are pairwise disjoint and all contain `(v + w)^⊥`).
-/

open scoped InnerProductSpace Pointwise Topology

namespace ParetoPeeling

namespace Durier

/-! ### Plane identities -/

lemma cross_perp_right (x y : Plane) : cross x (perp y) = ⟪x, y⟫_ℝ := by
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord, cross]; ring

lemma inner_perp_self (x : Plane) : ⟪x, perp x⟫_ℝ = 0 := by
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord]; ring

lemma cross_self (x : Plane) : cross x x = 0 := by
  simp only [cross]; ring

lemma perp_perp (x : Plane) : perp (perp x) = -x := by
  rw [plane_ext_iff]; simp

lemma continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → Plane} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => cross (f t) (g t) := by
  unfold cross; fun_prop

/-- The decomposition identity `(w × v)(u × z) = (w × u)(v × z) - (v × u)(w × z)`. -/
lemma cross_mul_cross (w v u z : Plane) :
    cross w v * cross u z = cross w u * cross v z - cross v u * cross w z := by
  simp only [cross]; ring

/-! ### The dual norm -/

variable (φ : PlanarNorm)

lemma dualNorm_smul_le {c : ℝ} (hc : 0 ≤ c) (n : Plane) : φ.dualNorm (c • n) ≤ c * φ.dualNorm n :=
  PlanarNorm.dualNorm_le_of_forall fun q => by
    rw [inner_smul_left, RCLike.conj_to_real, mul_assoc]
    exact mul_le_mul_of_nonneg_left (φ.inner_le_dualNorm_mul n q) hc

lemma dualNorm_smul_of_pos {c : ℝ} (hc : 0 < c) (n : Plane) : φ.dualNorm (c • n) = c * φ.dualNorm n := by
  refine le_antisymm (dualNorm_smul_le φ hc.le n) ?_
  have h := dualNorm_smul_le φ (inv_nonneg.mpr hc.le) (c • n)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  calc c * φ.dualNorm n ≤ c * (c⁻¹ * φ.dualNorm (c • n)) := mul_le_mul_of_nonneg_left h hc.le
    _ = φ.dualNorm (c • n) := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

lemma dualNorm_pos {n : Plane} (hn : n ≠ 0) : 0 < φ.dualNorm n := by
  have h := φ.div_le_dualNorm n hn
  have : 0 < ⟪n, n⟫_ℝ / φ n := div_pos (real_inner_self_pos.mpr hn) (φ.apply_pos hn)
  linarith

/-! ### Convexity of `t ↦ φ(z - t d)` -/

/-- Descent by convexity: if `φ(z - β d) ≤ φ(z)` and `0 ≤ t ≤ β`, then `φ(z - t d) ≤ φ(z)`. -/
lemma apply_sub_smul_le_of_le {z d : Plane} {β t : ℝ} (hβ : φ (z - β • d) ≤ φ z) (ht : 0 ≤ t)
    (htβ : t ≤ β) : φ (z - t • d) ≤ φ z := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hβpos : 0 < β := htpos.trans_le htβ
  set θ := t / β with hθ
  have hθ0 : 0 ≤ θ := div_nonneg ht hβpos.le
  have hθ1 : θ ≤ 1 := (div_le_one hβpos).mpr htβ
  have hθβ : θ * β = t := div_mul_cancel₀ t hβpos.ne'
  have key : z - t • d = (1 - θ) • z + θ • (z - β • d) := by
    rw [smul_sub, smul_smul, hθβ]; module
  calc φ (z - t • d) ≤ φ ((1 - θ) • z) + φ (θ • (z - β • d)) := by
        rw [key]; exact map_add_le_add _ _ _
    _ = (1 - θ) * φ z + θ * φ (z - β • d) := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * φ z + θ * φ z := by gcongr
    _ = φ z := by ring

/-- Rigidity by convexity: if `β < 0 < t` and `φ(z - t d) ≤ φ(z)`, then `φ(z) ≤ φ(z - β d)`. -/
lemma le_apply_sub_smul_of_le {z d : Plane} {β t : ℝ} (hβ : β < 0) (ht : 0 < t)
    (h : φ (z - t • d) ≤ φ z) : φ z ≤ φ (z - β • d) := by
  have hden : 0 < t - β := by linarith
  set θ := t / (t - β) with hθ
  have hθ0 : 0 < θ := div_pos ht hden
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  have hθdef : θ * (t - β) = t := div_mul_cancel₀ t hden.ne'
  have h2 : (1 - θ) * t = -(θ * β) := by linear_combination -hθdef
  have key : z = θ • (z - β • d) + (1 - θ) • (z - t • d) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, h2]; module
  have h3 : φ z ≤ θ * φ (z - β • d) + (1 - θ) * φ z :=
    calc φ z ≤ φ (θ • (z - β • d)) + φ ((1 - θ) • (z - t • d)) := by
          conv_lhs => rw [key]
          exact map_add_le_add _ _ _
      _ = θ * φ (z - β • d) + (1 - θ) * φ (z - t • d) := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hθ0, abs_of_nonneg (by linarith)]
      _ ≤ θ * φ (z - β • d) + (1 - θ) * φ z := by gcongr
  have h4 : θ * φ z ≤ θ * φ (z - β • d) := by linarith
  exact le_of_mul_le_mul_left h4 hθ0

/-- **The key computation.** If `⟨n, e⟩ = φ(e)`, `⟨n, d⟩ = 0` and `e × d ≠ 0`, then for
`β = (e × z)/(e × d)` the point `z - β d` lies on `ℝ e` and `φ(z - β d) = |⟨n, z⟩|`. -/
lemma apply_sub_smul_eq_abs_inner {n e d : Plane} (he : ⟪n, e⟫_ℝ = φ e) (hd : ⟪n, d⟫_ℝ = 0)
    (hed : cross e d ≠ 0) (z : Plane) :
    φ (z - (cross e z / cross e d) • d) = |⟪n, z⟫_ℝ| := by
  have key : z - (cross e z / cross e d) • d = (-(cross d z / cross e d)) • e :=
    calc z - (cross e z / cross e d) • d
        = (cross e d)⁻¹ • (cross e d • z) - (cross e z / cross e d) • d := by
          rw [smul_smul, inv_mul_cancel₀ hed, one_smul]
      _ = (cross e d)⁻¹ • (cross e z • d - cross d z • e) - (cross e z / cross e d) • d := by
          rw [cross_smul_eq]
      _ = (-(cross d z / cross e d)) • e := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; module
  have hz : ⟪n, z⟫_ℝ = -(cross d z / cross e d) * φ e := by
    have e1 : z = (-(cross d z / cross e d)) • e + (cross e z / cross e d) • d := by
      rw [← key]; abel
    conv_lhs => rw [e1]
    rw [inner_add_right, inner_smul_right, inner_smul_right, he, hd, mul_zero, add_zero]
  rw [key, map_smul_eq_mul, Real.norm_eq_abs, hz, abs_mul, abs_of_nonneg (apply_nonneg φ.toSeminorm e)]

/-- **Descent.** Under the hypotheses of `apply_sub_smul_eq_abs_inner` and `φ*(n) ≤ 1`:
`φ(z - t d) ≤ φ(z)` for `0 ≤ t ≤ (e × z)/(e × d)`. -/
lemma apply_sub_smul_le {n e d z : Plane} (hn : φ.dualNorm n ≤ 1) (he : ⟪n, e⟫_ℝ = φ e)
    (hd : ⟪n, d⟫_ℝ = 0) (hed : cross e d ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (htβ : t ≤ cross e z / cross e d) : φ (z - t • d) ≤ φ z :=
  apply_sub_smul_le_of_le φ (by
    rw [apply_sub_smul_eq_abs_inner φ he hd hed]; exact abs_inner_le_of_dualNorm_le_one φ hn z) ht htβ

/-- **Rigidity.** Under the hypotheses of `apply_sub_smul_eq_abs_inner` and `φ*(n) ≤ 1`: if
`(e × z)/(e × d) < 0` and `φ(z - t d) ≤ φ(z)` for some `t > 0`, then `φ(z) = |⟨n, z⟩|`. -/
lemma apply_eq_abs_inner_of_le {n e d z : Plane} (hn : φ.dualNorm n ≤ 1) (he : ⟪n, e⟫_ℝ = φ e)
    (hd : ⟪n, d⟫_ℝ = 0) (hed : cross e d ≠ 0) (hβ : cross e z / cross e d < 0) {t : ℝ} (ht : 0 < t)
    (h : φ (z - t • d) ≤ φ z) : φ z = |⟪n, z⟫_ℝ| :=
  le_antisymm ((le_apply_sub_smul_of_le φ hβ ht h).trans_eq (apply_sub_smul_eq_abs_inner φ he hd hed z))
    (abs_inner_le_of_dualNorm_le_one φ hn z)

/-! ### Two criteria for `x ∉ 𝒫(A)` (compact `A`) -/

lemma exists_pos_forall_le {A : Set Plane} (hA : IsCompact A) {f : Plane → ℝ} (hf : Continuous f)
    (hpos : ∀ a ∈ A, 0 < f a) : ∃ t : ℝ, 0 < t ∧ ∀ a ∈ A, t ≤ f a := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨a₀, ha₀, hmin⟩ := hA.exists_isMinOn hne hf.continuousOn
  exact ⟨f a₀, hpos a₀ ha₀, fun a ha => isMinOn_iff.mp hmin a ha⟩

/-- **Descent criterion.** Let `φ*(n) ≤ 1`, `⟨n, d⟩ = 0`, `d ≠ 0`, and `e₁, e₂` with `⟨n, eᵢ⟩ = φ(eᵢ)`,
`eᵢ × d ≠ 0`. If `A` is compact and each `a ∈ A` has `(eᵢ × (a - x))/(eᵢ × d) > 0` for some `i`, then
`x ∉ 𝒫(A)`: `x + t d` dominates `x` for some `t > 0`. -/
lemma not_mem_paretoHull_of_descent {A : Set Plane} (hA : IsCompact A) {n d e₁ e₂ x : Plane}
    (hn : φ.dualNorm n ≤ 1) (hd : ⟪n, d⟫_ℝ = 0) (hd0 : d ≠ 0) (he₁ : ⟪n, e₁⟫_ℝ = φ e₁)
    (he₂ : ⟪n, e₂⟫_ℝ = φ e₂) (h₁ : cross e₁ d ≠ 0) (h₂ : cross e₂ d ≠ 0)
    (hA' : ∀ a ∈ A, 0 < cross e₁ (a - x) / cross e₁ d ∨ 0 < cross e₂ (a - x) / cross e₂ d) :
    x ∉ paretoHull φ A := by
  have hcont : Continuous fun a : Plane =>
      max (cross e₁ (a - x) / cross e₁ d) (cross e₂ (a - x) / cross e₂ d) :=
    ((continuous_cross_right e₁).comp (continuous_id.sub continuous_const)).div_const _ |>.max
      (((continuous_cross_right e₂).comp (continuous_id.sub continuous_const)).div_const _)
  obtain ⟨t, ht, htle⟩ := exists_pos_forall_le hA hcont fun a ha => lt_max_iff.mpr (hA' a ha)
  refine not_mem_paretoHull_of_forall_le φ (y := x + t • d) ?_ fun a ha => ?_
  · intro h
    have h' : t • d = 0 := by simpa using h
    exact hd0 ((smul_eq_zero.mp h').resolve_left ht.ne')
  · rw [show a - (x + t • d) = (a - x) - t • d by abel]
    rcases le_max_iff.mp (htle a ha) with h | h
    · exact apply_sub_smul_le φ hn he₁ hd h₁ ht.le h
    · exact apply_sub_smul_le φ hn he₂ hd h₂ ht.le h

/-- For `p ∈ 𝒩*`: `⟨p, v_p⟩ = φ(v_p)`, `⟨p, -w_p⟩ = φ(-w_p)`, `v_p ≠ 0`, `w_p ≠ 0`. -/
lemma flatBasis_facts {p : Plane} (hp : p ∈ φ.cornerSet) :
    ⟪p, φ.flatV p⟫_ℝ = φ (φ.flatV p) ∧ ⟪p, -φ.flatW p⟫_ℝ = φ (-φ.flatW p) ∧
      φ.flatV p ≠ 0 ∧ φ.flatW p ≠ 0 := by
  have hb := φ.isFlatConeBasis_flatW_flatV hp
  refine ⟨by rw [real_inner_comm]; exact hb.v_mem, by rw [real_inner_comm]; exact hb.neg_w_mem, ?_, ?_⟩
  · intro h; have := hb.2.1; rw [h, norm_zero] at this; exact zero_ne_one this
  · intro h; have := hb.1; rw [h, norm_zero] at this; exact zero_ne_one this

/-- If `A` is compact, `p ∈ 𝒩*` and `A ∩ (x + Q_p) = ∅`, then `x ∉ 𝒫(A)`: `x + t p^⊥` dominates `x`. -/
lemma not_mem_paretoHull_of_flatCone {A : Set Plane} (hA : IsCompact A) {p x : Plane}
    (hp : p ∈ φ.cornerSet) (h : ∀ a ∈ A, a - x ∉ φ.flatCone p) : x ∉ paretoHull φ A := by
  obtain ⟨hv, hw, hv0, hw0⟩ := flatBasis_facts φ hp
  have hp1 : φ.dualNorm p = 1 := hp.1
  have hp0 : p ≠ 0 := PlanarNorm.ne_zero_of_dualNorm_eq_one hp1
  have h1 : cross (φ.flatV p) (perp p) = φ (φ.flatV p) := by
    rw [cross_perp_right, real_inner_comm, hv]
  have h2 : cross (-φ.flatW p) (perp p) = φ (-φ.flatW p) := by
    rw [cross_perp_right, real_inner_comm, hw]
  have hpos1 : 0 < φ (φ.flatV p) := φ.apply_pos hv0
  have hpos2 : 0 < φ (-φ.flatW p) := φ.apply_pos (neg_ne_zero.mpr hw0)
  refine not_mem_paretoHull_of_descent φ hA hp1.le (inner_perp_self p)
    (Durier.perp_ne_zero hp0) hv hw (by rw [h1]; exact hpos1.ne') (by rw [h2]; exact hpos2.ne')
    fun a ha => ?_
  have hQ := h a ha
  rw [φ.flatCone_eq_setOf_cross hp, Set.mem_setOf_eq, not_and_or, not_le, not_le] at hQ
  rcases hQ with hQ | hQ
  · left; rw [h1]; exact div_pos hQ hpos1
  · right; rw [h2, cross_neg_left]; exact div_pos (by linarith) hpos2

/-- If `A` is compact, `u ≠ 0` and `u × (a - x) < 0` for every `a ∈ A`, then `x ∉ 𝒫(A)`. -/
lemma not_mem_paretoHull_of_halfplane {A : Set Plane} (hA : IsCompact A) {u x : Plane} (hu : u ≠ 0)
    (h : ∀ a ∈ A, cross u (a - x) < 0) : x ∉ paretoHull φ A := by
  obtain ⟨s, hs1, hsu⟩ := PlanarNorm.exists_dualNorm_le_one_inner_eq (φ := φ) u
  have hφu : 0 < φ u := φ.apply_pos hu
  have hs0 : s ≠ 0 := by rintro rfl; rw [inner_zero_left] at hsu; linarith
  have hcross : cross u (-perp s) = -φ u := by
    rw [cross_neg_right, cross_perp_right, real_inner_comm, hsu]
  have hne : cross u (-perp s) ≠ 0 := by rw [hcross]; linarith
  refine not_mem_paretoHull_of_descent φ hA hs1 (d := -perp s)
    (by rw [inner_neg_right, inner_perp_self, neg_zero]) (neg_ne_zero.mpr (Durier.perp_ne_zero hs0))
    hsu hsu hne hne fun a ha => Or.inl ?_
  rw [hcross]; exact div_pos_of_neg_of_neg (h a ha) (by linarith)

/-! ### Interiors of the cones -/

/-- `{x | v_p × x < 0, w_p × x > 0} ⊆ int(Q_p)` for `p ∈ 𝒩*`. -/
lemma setOf_cross_subset_interior_flatCone {p : Plane} (hp : p ∈ φ.cornerSet) :
    {x | cross (φ.flatV p) x < 0 ∧ 0 < cross (φ.flatW p) x} ⊆ interior (φ.flatCone p) := by
  refine interior_maximal (fun x hx => ?_) ?_
  · rw [φ.flatCone_eq_setOf_cross hp]
    exact ⟨hx.1.le, hx.2.le⟩
  · exact (isOpen_lt (continuous_cross_right _) continuous_const).inter
      (isOpen_lt continuous_const (continuous_cross_right _))

/-- `int(Q_p) ⊆ {x | v_p × x < 0, w_p × x > 0}` for `p ∈ 𝒩*`. -/
lemma cross_lt_of_mem_interior_flatCone {p z : Plane} (hp : p ∈ φ.cornerSet)
    (hz : z ∈ interior (φ.flatCone p)) : cross (φ.flatV p) z < 0 ∧ 0 < cross (φ.flatW p) z := by
  have hpos := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  obtain ⟨t, ht, h1⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-φ.flatW p)
  obtain ⟨s, hs, h2⟩ := exists_pos_add_smul_mem_of_mem_interior hz (-φ.flatV p)
  rw [φ.flatCone_eq_setOf_cross hp] at h1 h2
  have e1 : cross (φ.flatV p) (z + t • -φ.flatW p) =
      cross (φ.flatV p) z + t * cross (φ.flatW p) (φ.flatV p) := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have e2 : cross (φ.flatW p) (z + s • -φ.flatV p) =
      cross (φ.flatW p) z - s * cross (φ.flatW p) (φ.flatV p) := by
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have h1' := h1.1
  have h2' := h2.2
  rw [e1] at h1'
  rw [e2] at h2'
  exact ⟨by nlinarith [mul_pos ht hpos], by nlinarith [mul_pos hs hpos]⟩

/-- `{x | v_p × x > 0, w_p × x > 0} ⊆ int(𝒬_p)` for `p ∈ 𝒩*`. -/
lemma setOf_cross_subset_interior_facetCone {p : Plane} (hp : p ∈ φ.cornerSet) :
    {x | 0 < cross (φ.flatV p) x ∧ 0 < cross (φ.flatW p) x} ⊆ interior (φ.facetCone p) := by
  refine interior_maximal (fun x hx => ?_) ?_
  · rw [φ.facetCone_eq_setOf_cross hp]
    exact ⟨hx.1.le, hx.2.le⟩
  · exact (isOpen_lt continuous_const (continuous_cross_right _)).inter
      (isOpen_lt continuous_const (continuous_cross_right _))

/-- For `p ∈ 𝒩*` and `u ∈ 𝒬_p \ {0}`, the cone `int(Q_{-p})` lies in the open halfplane `{u × · > 0}`. -/
lemma cross_pos_of_mem_facetCone {p u z : Plane} (hp : p ∈ φ.cornerSet) (hu : u ∈ φ.facetCone p)
    (hu0 : u ≠ 0) (hz : z ∈ interior (φ.flatCone (-p))) : 0 < cross u z := by
  have hb := φ.isFlatConeBasis_flatW_flatV hp
  set w := φ.flatW p
  set v := φ.flatV p
  have hpos : 0 < cross w v := hb.2.2.1
  have hvu : 0 ≤ cross v u := hb.cross_v_nonneg hu
  have hwu : 0 ≤ cross w u := hb.cross_w_nonneg hu
  have hz' := cross_lt_of_mem_interior_flatCone φ ((φ.neg_mem_cornerSet_iff).mpr hp) hz
  rw [(φ.flatW_neg_and_flatV_neg p).1, (φ.flatW_neg_and_flatV_neg p).2, cross_neg_left,
    cross_neg_left] at hz'
  have hvz : 0 < cross v z := by linarith [hz'.1]
  have hwz : cross w z < 0 := by linarith [hz'.2]
  have hid := cross_mul_cross w v u z
  by_contra hcon
  have hle : cross w v * cross u z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.mp hcon)
  have ha : cross w u * cross v z = 0 := by nlinarith [mul_nonneg hwu hvz.le, mul_nonneg hvu (neg_nonneg.mpr hwz.le)]
  have hb' : cross v u * cross w z = 0 := by nlinarith [mul_nonneg hwu hvz.le, mul_nonneg hvu (neg_nonneg.mpr hwz.le)]
  have hwu0 : cross w u = 0 := (mul_eq_zero.mp ha).resolve_right hvz.ne'
  have hvu0 : cross v u = 0 := (mul_eq_zero.mp hb').resolve_right hwz.ne
  have h0 := cross_smul_eq w v u
  rw [hwu0, hvu0, zero_smul, zero_smul, sub_zero] at h0
  exact hu0 ((smul_eq_zero.mp h0).resolve_left hpos.ne')

end Durier

open Durier

/-! ### The steps `⇒` -/

/-- **Step `⇒`, flat cones.** If `A ∩ (x + int(Q_p)) = ∅`, then for every `t > 0`,
`A ∩ (x + t (w_p + v_p) + Q_p) = ∅`, so `x + t (w_p + v_p) ∉ 𝒫(A)` (`not_mem_paretoHull_of_flatCone`). -/
theorem thm21FlatConeNecStep : Thm21FlatConeNecStep := by
  intro φ A hA x hx p hp hempty
  have hpos := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  obtain ⟨t, ht, hxt⟩ := exists_pos_add_smul_mem_of_mem_interior hx (φ.flatW p + φ.flatV p)
  refine not_mem_paretoHull_of_flatCone φ hA hp (x := x + t • (φ.flatW p + φ.flatV p))
    (fun a ha hmem => ?_) hxt
  have hin : a ∈ A ∩ (x +ᵥ interior (φ.flatCone p)) := by
    refine ⟨ha, mem_vadd_set_iff_sub_mem.mpr (setOf_cross_subset_interior_flatCone φ hp ?_)⟩
    rw [φ.flatCone_eq_setOf_cross hp] at hmem
    have e1 : cross (φ.flatV p) (a - x) =
        cross (φ.flatV p) (a - (x + t • (φ.flatW p + φ.flatV p))) - t * cross (φ.flatW p) (φ.flatV p) := by
      simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : cross (φ.flatW p) (a - x) =
        cross (φ.flatW p) (a - (x + t • (φ.flatW p + φ.flatV p))) + t * cross (φ.flatW p) (φ.flatV p) := by
      simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    refine ⟨?_, ?_⟩
    · rw [e1]; nlinarith [hmem.1, mul_pos ht hpos]
    · rw [e2]; nlinarith [hmem.2, mul_pos ht hpos]
  rw [hempty] at hin
  exact hin

/-- **Step `⇒`, halfplanes.** If `u × (a - x) ≤ 0` for every `a ∈ A`, then for every `t > 0`,
`u × (a - x - t u^⊥) < 0` on `A`, so `x + t u^⊥ ∉ 𝒫(A)` (`not_mem_paretoHull_of_halfplane`). -/
theorem thm21HalfplaneNecStep : Thm21HalfplaneNecStep := by
  intro φ A hA x hx u hu
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hxt⟩ := exists_pos_add_smul_mem_of_mem_interior hx (perp u)
  refine not_mem_paretoHull_of_halfplane φ hA hu (fun a ha => ?_) hxt
  have e : cross u (a - (x + t • perp u)) = cross u (a - x) - t * ⟪u, u⟫_ℝ := by
    simp only [cross, inner_eq_coord, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      perp_zero_coord, perp_one_coord]; ring
  rw [e]
  nlinarith [hcon a ha, mul_pos ht (real_inner_self_pos.mpr hu)]

namespace Durier

variable (φ : PlanarNorm)

/-- A point `u` of `{φ = 1}` which is not an extreme point of `{φ ≤ 1}` lies in a facet cone `𝒬_s`,
`s ∈ 𝒩*`: if `u` is interior to a segment `[y₁, y₂] ⊆ {φ ≤ 1}`, a subgradient `s` of `φ` at `u` exposes
`y₁ ≠ y₂`, so `#∂φ*(s) > 1`. -/
lemma exists_cornerSet_of_not_mem_extremeSet {u : Plane} (hu : φ u = 1) (hext : u ∉ φ.extremeSet) :
    ∃ s ∈ φ.cornerSet, u ∈ φ.facetCone s := by
  have hB : u ∈ {x : Plane | φ x ≤ 1} := by simp [hu]
  simp only [PlanarNorm.extremeSet, mem_extremePoints, not_and, not_forall] at hext
  obtain ⟨y₁, hy₁, y₂, hy₂, hseg, hne⟩ := hext hB
  obtain ⟨s, hs1, hsu⟩ := PlanarNorm.exists_dualNorm_le_one_inner_eq (φ := φ) u
  rw [hu] at hsu
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hle₁ : ⟪s, y₁⟫_ℝ ≤ 1 := (le_abs_self _).trans ((abs_inner_le_of_dualNorm_le_one φ hs1 y₁).trans hy₁)
  have hle₂ : ⟪s, y₂⟫_ℝ ≤ 1 := (le_abs_self _).trans ((abs_inner_le_of_dualNorm_le_one φ hs1 y₂).trans hy₂)
  have hsum : a * ⟪s, y₁⟫_ℝ + b * ⟪s, y₂⟫_ℝ = 1 := by
    rw [← hsu, ← hcomb, inner_add_right, inner_smul_right, inner_smul_right]
  have he₁ : ⟪s, y₁⟫_ℝ = 1 := by nlinarith
  have he₂ : ⟪s, y₂⟫_ℝ = 1 := by nlinarith
  have hφ₁ : φ y₁ = 1 := le_antisymm hy₁ (he₁ ▸ (le_abs_self _).trans (abs_inner_le_of_dualNorm_le_one φ hs1 y₁))
  have hφ₂ : φ y₂ = 1 := le_antisymm hy₂ (he₂ ▸ (le_abs_self _).trans (abs_inner_le_of_dualNorm_le_one φ hs1 y₂))
  have hs1' : φ.dualNorm s = 1 := by
    refine le_antisymm hs1 ?_
    have := φ.inner_le_dualNorm_mul s u
    rw [hsu, hu, mul_one] at this
    exact this
  have hy : y₁ ≠ y₂ := by
    rintro rfl
    rw [← add_smul, hab, one_smul] at hcomb
    exact hne hcomb hcomb
  refine ⟨s, ⟨hs1', fun hsub => hy ?_⟩, ?_⟩
  · rw [PlanarNorm.subdiff_dualNorm_eq hs1'] at hsub
    exact hsub ⟨hφ₁, he₁⟩ ⟨hφ₂, he₂⟩
  · show ⟪u, s⟫_ℝ = φ u
    rw [real_inner_comm, hsu, hu]

/-- **Pointwise `⇐`.** For every `A ⊆ ℝ²`, if `A ∩ (x + int(Q_p)) ≠ ∅` for every `p ∈ 𝒩*` and
`MeetsOpenHalfplanes A x`, then `x ∈ 𝒫(A)`. -/
theorem mem_paretoHull_of_cones {A : Set Plane} {x : Plane}
    (hQ : ∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅) (hH : MeetsOpenHalfplanes A x) :
    x ∈ paretoHull φ A := by
  intro y hyx
  by_contra hcon
  push Not at hcon
  set d := y - x with hd_def
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hyx
  set n₀ : Plane := -perp d
  have hn₀ : n₀ ≠ 0 := neg_ne_zero.mpr (Durier.perp_ne_zero hd0)
  set κ := φ.dualNorm n₀
  have hκ : 0 < κ := dualNorm_pos φ hn₀
  set n := κ⁻¹ • n₀
  have hn1 : φ.dualNorm n = 1 := by
    rw [dualNorm_smul_of_pos φ (inv_pos.mpr hκ), inv_mul_cancel₀ hκ.ne']
  have hdn : d = κ • perp n := by
    rw [perp_smul, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
    show d = perp (-perp d)
    rw [show -perp d = (-1 : ℝ) • perp d by rw [neg_one_smul], perp_smul, perp_perp, smul_neg,
      neg_one_smul, neg_neg]
  have hnd : ⟪n, d⟫_ℝ = 0 := by rw [hdn, inner_smul_right, inner_perp_self, mul_zero]
  have hdom : ∀ a ∈ A, φ ((a - x) - (1 : ℝ) • d) ≤ φ (a - x) := fun a ha => by
    rw [one_smul, hd_def, show a - x - (y - x) = a - y by abel]
    exact hcon a ha
  by_cases hn : n ∈ φ.cornerSet
  · -- `n ∈ 𝒩*`: a point of `A` in `x + int(Q_n)`.
    obtain ⟨hv, -, hv0, -⟩ := flatBasis_facts φ hn
    have hb := φ.isFlatConeBasis_flatW_flatV hn
    obtain ⟨a, ha, hmem⟩ := Set.nonempty_iff_ne_empty.mpr (hQ n hn)
    have hz := cross_lt_of_mem_interior_flatCone φ hn (mem_vadd_set_iff_sub_mem.mp hmem)
    have hvd : cross (φ.flatV n) d = κ * φ (φ.flatV n) := by
      rw [hdn, cross_smul_right, cross_perp_right, real_inner_comm, hv]
    have hvd0 : 0 < cross (φ.flatV n) d := by rw [hvd]; exact mul_pos hκ (φ.apply_pos hv0)
    have heq := apply_eq_abs_inner_of_le φ hn1.le hv hnd hvd0.ne' (div_neg_of_neg_of_pos hz.1 hvd0)
      one_pos (hdom a ha)
    rcases le_or_gt 0 ⟪n, a - x⟫_ℝ with hs | hs
    · rw [abs_of_nonneg hs] at heq
      have hmemQ : a - x ∈ φ.facetCone n := by
        show ⟪a - x, n⟫_ℝ = φ (a - x); rw [real_inner_comm, heq]
      linarith [hb.cross_v_nonneg hmemQ, hz.1]
    · rw [abs_of_neg hs] at heq
      have hmemQ : -(a - x) ∈ φ.facetCone n := by
        show ⟪-(a - x), n⟫_ℝ = φ (-(a - x))
        rw [inner_neg_left, real_inner_comm, ← heq]; exact (map_neg_eq_map _ _).symm
      have := hb.cross_w_nonneg hmemQ
      rw [cross_neg_right] at this
      linarith [hz.2]
  · -- `n ∉ 𝒩*`: the face `{φ = 1} ∩ {⟨n, ·⟩ = 1}` is a single point `q`.
    obtain ⟨q, hq1, hnq⟩ := φ.exists_dualNorm_eq n
    rw [hn1] at hnq
    have hq0 : q ≠ 0 := by rintro rfl; rw [map_zero] at hq1; exact zero_ne_one hq1
    have hsub : (subdiff φ.dualNorm n).Subsingleton := by
      by_contra h; exact hn ⟨hn1, h⟩
    rw [PlanarNorm.subdiff_dualNorm_eq hn1] at hsub
    obtain ⟨a, ha, hpos⟩ := hH (-q) (neg_ne_zero.mpr hq0)
    rw [cross_neg_left] at hpos
    have hqz : cross q (a - x) < 0 := by linarith
    have he : ⟪n, q⟫_ℝ = φ q := by rw [hnq, hq1]
    have hqd : cross q d = κ := by
      rw [hdn, cross_smul_right, cross_perp_right, real_inner_comm, hnq, mul_one]
    have heq := apply_eq_abs_inner_of_le φ hn1.le he hnd (by rw [hqd]; exact hκ.ne')
      (by rw [hqd]; exact div_neg_of_neg_of_pos hqz hκ) one_pos (hdom a ha)
    -- every `z ≠ 0` with `⟨n, z⟩ = φ(z)` is a positive multiple of `q`
    have hray : ∀ z : Plane, ⟪n, z⟫_ℝ = φ z → cross q z = 0 := by
      intro z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [cross]
      have hφz := φ.apply_pos hz0
      have hmem : (φ z)⁻¹ • z ∈ {q | φ q = 1 ∧ ⟪n, q⟫_ℝ = 1} :=
        ⟨φ.apply_inv_smul_self hz0, by rw [inner_smul_right, hz, inv_mul_cancel₀ hφz.ne']⟩
      have := hsub ⟨hq1, hnq⟩ hmem
      rw [this, cross_smul_left, cross_self, mul_zero]
    rcases le_or_gt 0 ⟪n, a - x⟫_ℝ with hs | hs
    · rw [abs_of_nonneg hs] at heq
      have := hray (a - x) heq.symm
      linarith
    · rw [abs_of_neg hs] at heq
      have := hray (-(a - x)) (by rw [inner_neg_right, ← heq]; exact (map_neg_eq_map _ _).symm)
      rw [cross_neg_right] at this
      linarith

/-- `MeetsOpenHalfplanes A x` persists near `x` (compactness of the unit circle). -/
lemma eventually_meetsOpenHalfplanes {A : Set Plane} {x : Plane} (hH : MeetsOpenHalfplanes A x) :
    ∀ᶠ x' in 𝓝 x, MeetsOpenHalfplanes A x' := by
  have key := (isCompact_sphere (0 : Plane) 1).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun x' u => ∃ a ∈ A, 0 < cross u (a - x')) fun u hu => by
      have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
      obtain ⟨a, ha, h⟩ := hH u hu0
      have hopen : IsOpen {z : Plane × Plane | 0 < cross z.2 (a - z.1)} :=
        isOpen_lt continuous_const (continuous_cross continuous_snd (continuous_const.sub continuous_fst))
      filter_upwards [hopen.mem_nhds (show (x, u) ∈ {z : Plane × Plane | 0 < cross z.2 (a - z.1)} from h)]
        with z hz
      exact ⟨a, ha, hz⟩
  filter_upwards [key] with x' hx' u hu0
  have hn : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  obtain ⟨a, ha, h⟩ := hx' _ hn
  rw [cross_smul_left] at h
  exact ⟨a, ha, pos_of_mul_pos_right h (inv_nonneg.mpr (norm_nonneg u))⟩

/-- The cone conditions `A ∩ (x + int(Q_p)) ≠ ∅` (`p ∈ 𝒩*`) persist near `x` when `MeetsOpenHalfplanes A x`
holds (compactness of the closure of `{(w_p, v_p) | p ∈ 𝒩*}` and disjointness of the `int(𝒬_p)`). -/
lemma eventually_flatCones {A : Set Plane} {x : Plane}
    (hQ : ∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅) (hH : MeetsOpenHalfplanes A x) :
    ∀ᶠ x' in 𝓝 x, ∀ p ∈ φ.cornerSet, A ∩ (x' +ᵥ interior (φ.flatCone p)) ≠ ∅ := by
  set B : Set (Plane × Plane) := (fun p => (φ.flatW p, φ.flatV p)) '' φ.cornerSet
  set S : Set (Plane × Plane) := Metric.sphere (0 : Plane) 1 ×ˢ Metric.sphere (0 : Plane) 1
  have hBS : B ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    have hb := φ.isFlatConeBasis_flatW_flatV hp
    exact ⟨mem_sphere_zero_iff_norm.mpr hb.1, mem_sphere_zero_iff_norm.mpr hb.2.1⟩
  have hKc : IsCompact (closure B) :=
    ((isCompact_sphere (0 : Plane) 1).prod (isCompact_sphere (0 : Plane) 1)).closure_of_subset hBS
  have hKS : closure B ⊆ S :=
    closure_minimal hBS (Metric.isClosed_sphere.prod Metric.isClosed_sphere)
  have key := hKc.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun x' wv => ∀ p ∈ φ.cornerSet, (φ.flatW p, φ.flatV p) = wv →
      ∃ a ∈ A, cross wv.2 (a - x') < 0 ∧ 0 < cross wv.1 (a - x')) ?_
  · filter_upwards [key] with x' hx' p hp
    obtain ⟨a, ha, h1, h2⟩ := hx' _ (subset_closure ⟨p, hp, rfl⟩) p hp rfl
    exact Set.nonempty_iff_ne_empty.mp
      ⟨a, ha, mem_vadd_set_iff_sub_mem.mpr (setOf_cross_subset_interior_flatCone φ hp ⟨h1, h2⟩)⟩
  rintro ⟨w, v⟩ hwv
  obtain ⟨hw1, hv1⟩ := hKS hwv
  rw [mem_sphere_zero_iff_norm] at hw1 hv1
  have hv0 : v ≠ 0 := by rintro rfl; rw [norm_zero] at hv1; exact zero_ne_one hv1
  by_cases hneg : w = -v
  · -- degenerate limit: the cones `int(Q_p)` near `(w, v)` contain a fixed open halfplane
    subst hneg
    obtain ⟨a, ha, h⟩ := hH (-v) (neg_ne_zero.mpr hv0)
    set U : Set (Plane × (Plane × Plane)) :=
      {z | cross z.2.2 (a - z.1) < 0 ∧ 0 < cross z.2.1 (a - z.1)}
    have hU : IsOpen U :=
      (isOpen_lt (continuous_cross (continuous_snd.comp continuous_snd)
          (continuous_const.sub continuous_fst)) continuous_const).inter
        (isOpen_lt continuous_const (continuous_cross (continuous_fst.comp continuous_snd)
          (continuous_const.sub continuous_fst)))
    have hmem : (x, (-v, v)) ∈ U := by
      refine ⟨?_, h⟩
      show cross v (a - x) < 0
      rw [cross_neg_left] at h; linarith
    filter_upwards [hU.mem_nhds hmem] with z hz p _ hpz
    obtain ⟨hz1, hz2⟩ : cross z.2.2 (a - z.1) < 0 ∧ 0 < cross z.2.1 (a - z.1) := hz
    rw [← hpz] at hz1 hz2 ⊢
    exact ⟨a, ha, hz1, hz2⟩
  · -- nondegenerate limit: all `(w_p, v_p)` near `(w, v)` belong to a single `p₀`
    set z₀ := perp (v + w)
    have hvw : v + w ≠ 0 := fun h => hneg (by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h)
    have hsq := real_inner_self_pos.mpr hvw
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv1, one_pow]
    have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw1, one_pow]
    simp only [inner_add_left, inner_add_right, hvv, hww, real_inner_comm v w] at hsq
    have hcv : 0 < cross v z₀ := by
      rw [cross_perp_right, inner_add_right, hvv]; linarith
    have hcw : 0 < cross w z₀ := by
      rw [cross_perp_right, inner_add_right, hww, real_inner_comm v w]; linarith
    set V : Set (Plane × Plane) := {wv | 0 < cross wv.2 z₀ ∧ 0 < cross wv.1 z₀}
    have hV : IsOpen V :=
      (isOpen_lt continuous_const (continuous_cross continuous_snd continuous_const)).inter
        (isOpen_lt continuous_const (continuous_cross continuous_fst continuous_const))
    obtain ⟨_, hp₀V, ⟨p₀, hp₀, rfl⟩⟩ := mem_closure_iff.mp hwv V hV ⟨hcv, hcw⟩
    obtain ⟨a, ha, hmem⟩ := Set.nonempty_iff_ne_empty.mpr (hQ p₀ hp₀)
    have hU : {x' : Plane | a - x' ∈ interior (φ.flatCone p₀)} ∈ 𝓝 x :=
      (isOpen_interior.preimage (continuous_const.sub continuous_id)).mem_nhds
        (mem_vadd_set_iff_sub_mem.mp hmem)
    filter_upwards [prod_mem_nhds hU (hV.mem_nhds ⟨hcv, hcw⟩)] with z hz p hp hpz
    obtain ⟨hz1, hz2⟩ := hz
    rw [← hpz] at hz2 ⊢
    have hpp : p = p₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (φ.disjoint_interior_facetCone hne)
        (setOf_cross_subset_interior_facetCone φ hp hz2)
        (setOf_cross_subset_interior_facetCone φ hp₀ hp₀V)
    subst hpp
    exact ⟨a, ha, cross_lt_of_mem_interior_flatCone φ hp hz1⟩

end Durier

/-! ### The steps `⇐` and the polyhedral case -/

/-- **Step `⇐`, halfplanes from extreme points.** For `u ≠ 0`, normalize `φ(u) = 1`: if `u ∈ ℰ`, use the
halfplane condition at `u`; otherwise `u ∈ 𝒬_s` for some `s ∈ 𝒩*`
(`Durier.exists_cornerSet_of_not_mem_extremeSet`), and `int(Q_{-s}) ⊆ {u × · > 0}`. -/
theorem thm21HalfplaneOfExtremeStep : Thm21HalfplaneOfExtremeStep := by
  intro φ A x hQ hE u hu
  set u' := (φ u)⁻¹ • u
  have hu'1 : φ u' = 1 := φ.apply_inv_smul_self hu
  have hu'0 : u' ≠ 0 := by rintro h; rw [h, map_zero] at hu'1; exact zero_ne_one hu'1
  have hφu := φ.apply_pos hu
  suffices h : ∃ a ∈ A, 0 < cross u' (a - x) by
    obtain ⟨a, ha, h⟩ := h
    rw [cross_smul_left] at h
    exact ⟨a, ha, pos_of_mul_pos_right h (inv_nonneg.mpr hφu.le)⟩
  by_cases hext : u' ∈ φ.extremeSet
  · obtain ⟨a, ha, hmem⟩ := Set.nonempty_iff_ne_empty.mpr (hE u' hext)
    exact ⟨a, ha, (mem_vadd_interior_halfspace_perp_iff hu'0).mp hmem⟩
  · obtain ⟨s, hs, hus⟩ := exists_cornerSet_of_not_mem_extremeSet φ hu'1 hext
    obtain ⟨a, ha, hmem⟩ :=
      Set.nonempty_iff_ne_empty.mpr (hQ (-s) ((φ.neg_mem_cornerSet_iff).mpr hs))
    exact ⟨a, ha, cross_pos_of_mem_facetCone φ hs hus hu'0 (mem_vadd_set_iff_sub_mem.mp hmem)⟩

/-- **Step, polyhedral case.** If `φ` is polyhedral, every `u ≠ 0` lies in some `𝒬_p`, `p ∈ 𝒩*`, and
`int(Q_{-p}) ⊆ {u × · > 0}`. -/
theorem thm21HalfplaneOfPolyhedralStep : Thm21HalfplaneOfPolyhedralStep := by
  intro φ hpoly A x hQ u hu
  have hmem : u ∈ ⋃ p ∈ φ.cornerSet, φ.facetCone p := by rw [hpoly.2]; exact Set.mem_univ u
  obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp hmem
  obtain ⟨a, ha, hmem'⟩ := Set.nonempty_iff_ne_empty.mpr (hQ (-p) ((φ.neg_mem_cornerSet_iff).mpr hp))
  exact ⟨a, ha, cross_pos_of_mem_facetCone φ hp hup hu (mem_vadd_set_iff_sub_mem.mp hmem')⟩

/-- **Step `⇐`.** Both conditions hold near `x` (`Durier.eventually_meetsOpenHalfplanes`,
`Durier.eventually_flatCones`), and they give membership in `𝒫(A)` (`Durier.mem_paretoHull_of_cones`). -/
theorem thm21SufficiencyStep : Thm21SufficiencyStep := by
  intro φ A x hQ hH
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [eventually_meetsOpenHalfplanes hH, eventually_flatCones φ hQ hH] with x' h1 h2
  exact mem_paretoHull_of_cones φ h2 h1

/-- **Theorem 2.1** (`thm:cone_efficient`), proved for every
compact `A ⊆ ℝ²` (the paper cites Durier-Michelot 1986 and Durier 1987). -/
theorem thm21 : Thm21DurierStmt :=
  thm21_of_steps thm21FlatConeNecStep thm21HalfplaneNecStep thm21HalfplaneOfExtremeStep
    thm21HalfplaneOfPolyhedralStep thm21SufficiencyStep

/-! ### Corollary 2.2 (Thisse-Ward-Wendell): `𝒫(A) = conv(A)` for strictly convex `{φ ≤ 1}` -/

namespace Durier

variable (φ : PlanarNorm)

/-- Carathéodory in the plane: the convex hull of a compact `A ⊆ ℝ²` is compact (the image of
`Δ² × A³` under `(w, z) ↦ ∑ wᵢ zᵢ`). -/
lemma isCompact_convexHull {A : Set Plane} (hA : IsCompact A) : IsCompact (convexHull ℝ A) := by
  classical
  set F : (Fin 3 → ℝ) × (Fin 3 → Plane) → Plane := fun wz => ∑ i, wz.1 i • wz.2 i
  set K : Set ((Fin 3 → ℝ) × (Fin 3 → Plane)) :=
    stdSimplex ℝ (Fin 3) ×ˢ Set.univ.pi fun _ => A
  have hK : IsCompact K := (isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin 3)).prod (isCompact_univ_pi fun _ => hA)
  have hF : Continuous F := by fun_prop
  suffices h : convexHull ℝ A = F '' K by rw [h]; exact hK.image hF
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨ι, _, z, w, hzA, hind, hw0, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin 3) := by
      have h1 := hind.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ 2 :=
        (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin])
      rw [Fintype.card_fin]
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hne : Nonempty ι := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hw1
    obtain ⟨i₀⟩ := hne
    set w' : Fin 3 → ℝ := fun j => ∑ i, if e i = j then w i else 0
    set z' : Fin 3 → Plane := fun j => if h : ∃ i, e i = j then z h.choose else z i₀
    have hz'e : ∀ i, z' (e i) = z i := fun i => by
      have h : ∃ i', e i' = e i := ⟨i, rfl⟩
      simp only [z', dif_pos h]
      rw [e.injective h.choose_spec]
    have hsum : ∀ g : Fin 3 → Plane, ∑ j, w' j • g j = ∑ i, w i • g (e i) := fun g => by
      simp only [w', Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp
    refine ⟨(w', z'), ⟨⟨fun j => Finset.sum_nonneg fun i _ => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
    · split_ifs
      · exact (hw0 i).le
      · exact le_rfl
    · simp only [w']
      rw [Finset.sum_comm]
      simpa using hw1
    · simp only [z']
      split_ifs with h
      · exact hzA ⟨_, rfl⟩
      · exact hzA ⟨_, rfl⟩
    · show ∑ j, w' j • z' j = x
      rw [hsum]
      simp only [hz'e]
      exact hx
  · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    exact (convex_convexHull ℝ A).sum_mem (fun i _ => hw.1 i) (by simpa using hw.2)
      fun i _ => subset_convexHull ℝ A (hz i (Set.mem_univ i))

/-- For every norm `φ` and compact `A`, `𝒫(A) ⊆ conv(A)`: a point outside the compact convex set `conv(A)`
is strictly separated from it by a line, and `not_mem_paretoHull_of_halfplane` applies. -/
lemma paretoHull_subset_convexHull {A : Set Plane} (hA : IsCompact A) :
    paretoHull φ A ⊆ convexHull ℝ A := by
  intro x hx
  by_contra hxc
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · obtain ⟨a, ha, -⟩ := hx (x + pt 1 0) (by simpa using pt_one_zero_ne_zero)
    exact ha
  obtain ⟨f, c, hfA, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ A)
    (isCompact_convexHull hA).isClosed hxc
  set ξ := (InnerProductSpace.toDual ℝ Plane).symm f
  have hξ : ∀ z, ⟪ξ, z⟫_ℝ = f z := fun z => InnerProductSpace.toDual_symm_apply
  have hpu : perp (-perp ξ) = ξ := by
    rw [show -perp ξ = (-1 : ℝ) • perp ξ by rw [neg_one_smul], perp_smul, perp_perp, smul_neg,
      neg_one_smul, neg_neg]
  have h : ∀ a ∈ A, cross (-perp ξ) (a - x) < 0 := fun a ha => by
    rw [cross_eq_inner_perp, hpu, inner_sub_right, hξ, hξ]
    linarith [hfA a (subset_convexHull ℝ A ha)]
  have hu : -perp ξ ≠ 0 := by
    intro hu0
    have := h a₀ ha₀
    rw [hu0] at this
    simp [cross] at this
  exact not_mem_paretoHull_of_halfplane φ hA hu h hx

/-- A vector `v` with `q × v = 0` is `(⟨q, v⟩/⟨q, q⟩) q`, for `q ≠ 0`. -/
lemma eq_smul_of_cross_eq_zero {q v : Plane} (hq : q ≠ 0) (h : cross q v = 0) :
    v = (⟪q, v⟫_ℝ / ⟪q, q⟫_ℝ) • q := by
  have hqq : ⟪q, q⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hq).ne'
  refine eq_of_inner_eq_of_inner_perp_eq hq ?_ ?_
  · rw [real_inner_smul_left, div_mul_cancel₀ _ hqq, real_inner_comm]
  · rw [real_inner_smul_left, real_inner_comm, ← cross_eq_inner_perp, h, real_inner_comm,
      inner_perp_self, mul_zero]

/-- If `x ∈ conv(A)`, `q ≠ 0` and `A ⊆ x + {q × · ≥ 0}`, then `A` meets the ray `x + ℝ₊ q`. -/
lemma exists_mem_ray_of_mem_convexHull {A : Set Plane} {x q : Plane} (hx : x ∈ convexHull ℝ A)
    (hq : q ≠ 0) (hA : ∀ a ∈ A, 0 ≤ cross q (a - x)) :
    ∃ a ∈ A, ∃ l : ℝ, 0 ≤ l ∧ a - x = l • q := by
  obtain ⟨ι, _, w, z, hw0, hw1, hzA, hx⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hsum0 : ∑ i, w i • (z i - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hx, sub_self]
  have hlin : ∀ r : Plane, ∑ i, w i * ⟪r, z i - x⟫_ℝ = 0 := fun r => by
    simp_rw [← inner_smul_right]
    rw [← inner_sum, hsum0, inner_zero_right]
  have hc : ∑ i, w i * cross q (z i - x) = 0 := by simpa only [cross_eq_inner_perp] using hlin (perp q)
  have hc0 : ∀ i, w i * cross q (z i - x) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw0 i) (hA _ (hzA i))).mp hc i
      (Finset.mem_univ i)
  have hqq : 0 < ⟪q, q⟫_ℝ := real_inner_self_pos.mpr hq
  by_contra hno
  push Not at hno
  have hneg : ∀ i, 0 < w i → ⟪q, z i - x⟫_ℝ < 0 := fun i hi => by
    have hci : cross q (z i - x) = 0 := (mul_eq_zero.mp (hc0 i)).resolve_left hi.ne'
    have hv := eq_smul_of_cross_eq_zero hq hci
    by_contra hge
    push Not at hge
    exact hno (z i) (hzA i) _ (div_nonneg hge hqq.le) hv
  obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < w i := by
    by_contra h
    push Not at h
    have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have hlt : ∑ i, w i * ⟪q, z i - x⟫_ℝ < 0 := by
    refine Finset.sum_neg' (fun i _ => ?_) ⟨i₁, Finset.mem_univ _, mul_neg_of_pos_of_neg hi₁ (hneg i₁ hi₁)⟩
    rcases (hw0 i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact (mul_neg_of_pos_of_neg h (hneg i h)).le
  linarith [hlin q]

/-- Normalization: for `d ≠ 0` there are `n` with `φ*(n) = 1` and `κ > 0` with `d = κ n^⊥`. -/
lemma exists_dualNorm_eq_one_smul_perp {d : Plane} (hd0 : d ≠ 0) :
    ∃ n : Plane, ∃ κ : ℝ, φ.dualNorm n = 1 ∧ 0 < κ ∧ d = κ • perp n := by
  have hn₀ : -perp d ≠ 0 := neg_ne_zero.mpr (Durier.perp_ne_zero hd0)
  have hκ := dualNorm_pos φ hn₀
  refine ⟨(φ.dualNorm (-perp d))⁻¹ • -perp d, φ.dualNorm (-perp d), ?_, hκ, ?_⟩
  · rw [dualNorm_smul_of_pos φ (inv_pos.mpr hκ), inv_mul_cancel₀ hκ.ne']
  · rw [perp_smul, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul,
      show -perp d = (-1 : ℝ) • perp d by rw [neg_one_smul], perp_smul, perp_perp, smul_neg,
      neg_one_smul, neg_neg]

/-- For `φ*(n) = 1`, `n ∉ 𝒩*`: the face `{φ = 1} ∩ {⟨n, ·⟩ = 1}` is a single point `q`, and every `z` with
`⟨n, z⟩ = φ(z)` is `φ(z) q`. -/
lemma exists_face_point {n : Plane} (hn1 : φ.dualNorm n = 1) (hn : n ∉ φ.cornerSet) :
    ∃ q : Plane, φ q = 1 ∧ ⟪n, q⟫_ℝ = 1 ∧ ∀ z : Plane, ⟪n, z⟫_ℝ = φ z → z = φ z • q := by
  obtain ⟨q, hq1, hnq⟩ := φ.exists_dualNorm_eq n
  rw [hn1] at hnq
  have hsub : (subdiff φ.dualNorm n).Subsingleton := by
    by_contra h; exact hn ⟨hn1, h⟩
  rw [PlanarNorm.subdiff_dualNorm_eq hn1] at hsub
  refine ⟨q, hq1, hnq, fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hφz := φ.apply_pos hz0
  have hmem : (φ z)⁻¹ • z ∈ {q | φ q = 1 ∧ ⟪n, q⟫_ℝ = 1} :=
    ⟨φ.apply_inv_smul_self hz0, by rw [inner_smul_right, hz, inv_mul_cancel₀ hφz.ne']⟩
  rw [hsub ⟨hq1, hnq⟩ hmem, smul_smul, mul_inv_cancel₀ hφz.ne', one_smul]

/-- If `{φ ≤ 1}` is strictly convex (`𝒩* = ∅`), then `conv(A) ⊆ 𝒫(A)` for every `A`. For `y ≠ x` and
`d = y - x = κ n^⊥`, the face of `{φ ≤ 1}` exposed by `n` is a point `q`; either `A` has a point in
`x + {q × · < 0}` (rigidity), or `x ∈ conv(A)` forces a point `a ∈ A ∩ (x + ℝ₊ q)`, at which
`φ(a - y) ≥ ⟨n, a - y⟩ = ⟨n, a - x⟩ = φ(a - x)` with equality only for `y = x`. -/
lemma convexHull_subset_paretoHull (hφ : φ.IsStrictlyConvexBall) (A : Set Plane) :
    convexHull ℝ A ⊆ paretoHull φ A := by
  intro x hx y hyx
  by_contra hcon
  push Not at hcon
  have hd0 : y - x ≠ 0 := sub_ne_zero.mpr hyx
  obtain ⟨n, κ, hn1, hκ, hdn⟩ := exists_dualNorm_eq_one_smul_perp φ hd0
  have hnd : ⟪n, y - x⟫_ℝ = 0 := by rw [hdn, inner_smul_right, inner_perp_self, mul_zero]
  have hn : n ∉ φ.cornerSet := by
    rw [show φ.cornerSet = ∅ from hφ]; exact Set.notMem_empty n
  obtain ⟨q, hq1, hnq, hray⟩ := exists_face_point φ hn1 hn
  have hq0 : q ≠ 0 := by rintro rfl; rw [map_zero] at hq1; exact zero_ne_one hq1
  have hdom : ∀ a ∈ A, φ ((a - x) - (1 : ℝ) • (y - x)) ≤ φ (a - x) := fun a ha => by
    rw [one_smul, show a - x - (y - x) = a - y by abel]
    exact hcon a ha
  have hcross : ∀ z : Plane, ⟪n, z⟫_ℝ = φ z → cross q z = 0 := fun z hz => by
    rw [hray z hz, cross_smul_right, cross_self, mul_zero]
  by_cases hneg : ∃ a ∈ A, cross q (a - x) < 0
  · obtain ⟨a, ha, hqz⟩ := hneg
    have he : ⟪n, q⟫_ℝ = φ q := by rw [hnq, hq1]
    have hqd : cross q (y - x) = κ := by
      rw [hdn, cross_smul_right, cross_perp_right, real_inner_comm, hnq, mul_one]
    have heq := apply_eq_abs_inner_of_le φ hn1.le he hnd (by rw [hqd]; exact hκ.ne')
      (by rw [hqd]; exact div_neg_of_neg_of_pos hqz hκ) one_pos (hdom a ha)
    rcases le_or_gt 0 ⟪n, a - x⟫_ℝ with hs | hs
    · rw [abs_of_nonneg hs] at heq
      have := hcross (a - x) heq.symm
      linarith
    · rw [abs_of_neg hs] at heq
      have := hcross (-(a - x)) (by rw [inner_neg_right, ← heq]; exact (map_neg_eq_map _ _).symm)
      rw [cross_neg_right] at this
      linarith
  · push Not at hneg
    obtain ⟨a, ha, l, hl, hax⟩ := exists_mem_ray_of_mem_convexHull hx hq0 hneg
    have h1 : φ (a - y) ≤ l := by
      refine (hcon a ha).trans (le_of_eq ?_)
      rw [hax, map_smul_eq_mul, hq1, Real.norm_eq_abs, abs_of_nonneg hl, mul_one]
    have hay : a - y = l • q - (y - x) := by rw [← hax]; abel
    have h2 : ⟪n, a - y⟫_ℝ = l := by
      rw [hay, inner_sub_right, inner_smul_right, hnq, hnd, mul_one, sub_zero]
    have h3 : ⟪n, a - y⟫_ℝ = φ (a - y) :=
      le_antisymm ((le_abs_self _).trans (abs_inner_le_of_dualNorm_le_one φ hn1.le _)) (h1.trans h2.ge)
    have h4 := hray (a - y) h3
    rw [← h3, h2, ← hax] at h4
    exact hyx (sub_right_injective h4)

end Durier

/-- **Corollary 2.2** (unlabeled; cited there: Thisse-Ward-Wendell
1984): if `{φ ≤ 1}` is strictly convex (`𝒩* = ∅`), then `𝒫(A) = conv(A)` for every compact `A ⊆ ℝ²`.
Proved directly: `𝒫(A) ⊆ conv(A)` holds for every norm (`Durier.paretoHull_subset_convexHull`), and
`conv(A) ⊆ 𝒫(A)` uses the strict convexity (`Durier.convexHull_subset_paretoHull`). -/
theorem cor22 : Cor22ThisseStmt := fun φ hφ A hA =>
  Set.Subset.antisymm (Durier.paretoHull_subset_convexHull φ hA)
    (Durier.convexHull_subset_paretoHull φ hφ A)

end ParetoPeeling
