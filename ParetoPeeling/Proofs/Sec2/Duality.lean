import ParetoPeeling.Steps.Sec2.Prop24
import ParetoPeeling.Proofs.Sec2.LocalBoundedness

/-! # Proofs of Propositions 2.2, 2.3 and 2.4 (Section 2.5, Duality)

Proofs of the steps stated in `ParetoPeeling.Steps.Sec2.Prop22`, `...Prop23` and `...Prop24`,
ending with

* `prop22 : Prop22Stmt` (Proposition 2.2, `prop:formula_thing`);
* `prop23 : Prop23KeyDualityStmt` (Proposition 2.3, `prop:key-duality`);
* `prop24 : Prop24NoncoerciveStmt` (Proposition 2.4, `prop:noncoercive`);
* `prop26 : Prop26ContinuityStmt` (Proposition 2.6), from `prop26_of_prop23_prop24`.

The steps `Prop24DecompositionStep` (eq. `eq:decomposition_round_flat`, "as is well known") and
`Prop24FacetBoundaryStep` (not stated in the paper) both follow from
`PlanarNorm.exists_mem_interior_facetCone_of_notMem_coneOf`: if `x ∉ cone(ℰ)`, then `x ≠ 0`, `x / φ(x)` is not an
extreme point of `{φ ≤ 1}`, so it lies in an open segment `]a, b[` of `{φ ≤ 1}` with `a ≠ b`; a supporting
functional `r` at `x / φ(x)` (`φ^*(r) ≤ 1`, `⟨r, x / φ(x)⟩ = 1`) is then `1` at `a` and `b`, so `φ^*(r) = 1`,
`a, b ∈ ∂φ^*(r)`, `r ∈ 𝒩*`, and `x` lies in the open cone spanned by `a, b`, inside `int(𝒬_r)`.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-! ### Elementary lemmas -/

/-- `ξ ↦ ξ^⊥` as a linear equivalence of `ℝ²` (inverse `ξ ↦ -ξ^⊥`). -/
noncomputable def perpLinearEquiv : Plane ≃ₗ[ℝ] Plane where
  toFun := perp
  invFun x := -perp x
  map_add' x y := by simpa using perp_add_smul 1 1 x y
  map_smul' c x := by simpa using perp_add_smul c 0 x x
  left_inv x := by simp [perp_perp]
  right_inv x := by simp [perp_neg, perp_perp]

/-- `ξ ↦ (-ξ)^⊥` as a homeomorphism of `ℝ²`. -/
noncomputable def negPerpHomeomorph : Plane ≃ₜ Plane :=
  (Homeomorph.neg Plane).trans (LinearEquiv.toContinuousLinearEquiv perpLinearEquiv).toHomeomorph

lemma negPerpHomeomorph_apply (ξ : Plane) : negPerpHomeomorph ξ = perp (-ξ) := rfl

/-- If `s` is a neighbourhood of `x`, then `x ± t u ∈ s` for some `t > 0`. -/
lemma exists_pos_add_sub_mem {s : Set Plane} {x : Plane} (hs : s ∈ nhds x) (u : Plane) :
    ∃ t : ℝ, 0 < t ∧ x + t • u ∈ s ∧ x - t • u ∈ s := by
  have h1 : Filter.Tendsto (fun t : ℝ => x + t • u) (nhds 0) (nhds x) :=
    (by fun_prop : Continuous fun t : ℝ => x + t • u).tendsto' 0 x (by simp)
  have h2 : Filter.Tendsto (fun t : ℝ => x - t • u) (nhds 0) (nhds x) :=
    (by fun_prop : Continuous fun t : ℝ => x - t • u).tendsto' 0 x (by simp)
  obtain ⟨t, ⟨ha, hb⟩, ht⟩ := ((((h1.eventually hs).and (h2.eventually hs)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨t, ht, ha, hb⟩

/-- Two vectors with `a × b = 0` on which a linear functional is `1` are equal. -/
lemma eq_of_cross_eq_zero_of_inner_eq_one {a b r : Plane} (h : cross a b = 0) (ha : ⟪r, a⟫_ℝ = 1)
    (hb : ⟪r, b⟫_ℝ = 1) : a = b := by
  simp only [cross] at h
  rw [inner_eq_coord] at ha hb
  rw [plane_ext_iff]
  constructor
  · linear_combination r 1 * h - a 0 * hb + b 0 * ha
  · linear_combination -(r 0) * h - a 1 * hb + b 1 * ha

namespace PlanarNorm

variable {φ : PlanarNorm}

/-- The unit ball `{φ ≤ 1}` is compact. -/
lemma isCompact_unitBall (φ : PlanarNorm) : IsCompact {q : Plane | φ q ≤ 1} := by
  obtain ⟨c, hc, h⟩ := φ.exists_pos_mul_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le φ.continuous continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1 / c, fun q hq => ?_⟩
  have hq' : φ q ≤ 1 := hq
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc]
  have := h q
  linarith [mul_comm c ‖q‖]

/-- A vector outside `cone(ℰ)` lies in `int(𝒬_r)` for some `r ∈ 𝒩*` (eq. `eq:decomposition_round_flat`,
together with the boundary rays of the `𝒬_r`). -/
theorem exists_mem_interior_facetCone_of_notMem_coneOf {x : Plane} (hx : x ∉ coneOf φ.extremeSet) :
    ∃ r ∈ φ.cornerSet, x ∈ interior (φ.facetCone r) := by
  obtain ⟨e₀, he₀⟩ := φ.isCompact_unitBall.extremePoints_nonempty ⟨0, by simp⟩
  have hx0 : x ≠ 0 := by
    rintro rfl; exact hx ⟨0, le_rfl, e₀, he₀, (zero_smul ℝ e₀).symm⟩
  have hφx : 0 < φ x := apply_pos (φ := φ) hx0
  obtain ⟨q, hq_def⟩ : ∃ q : Plane, q = (φ x)⁻¹ • x := ⟨_, rfl⟩
  have hq1 : φ q = 1 := hq_def ▸ apply_inv_smul_self hx0
  have hxq : x = φ x • q := by rw [hq_def, smul_smul, mul_inv_cancel₀ hφx.ne', one_smul]
  have hqE : q ∉ φ.extremeSet := fun h => hx ⟨φ x, hφx.le, q, h, hxq⟩
  rw [extremeSet, mem_extremePoints] at hqE
  push Not at hqE
  obtain ⟨a, ha, b, hb, ⟨α, β, hα, hβ, hαβ, hq⟩, hne⟩ := hqE (show φ q ≤ 1 from hq1.le)
  have ha' : φ a ≤ 1 := ha
  have hb' : φ b ≤ 1 := hb
  -- a supporting functional `r` at `q`
  obtain ⟨r, hr1, hrq⟩ := exists_dualNorm_le_one_inner_eq (φ := φ) q
  have hra : ⟪r, a⟫_ℝ ≤ 1 :=
    (inner_le_dualNorm_mul (φ := φ) r a).trans (mul_le_one₀ hr1 (apply_nonneg _ _) ha')
  have hrb : ⟪r, b⟫_ℝ ≤ 1 :=
    (inner_le_dualNorm_mul (φ := φ) r b).trans (mul_le_one₀ hr1 (apply_nonneg _ _) hb')
  have hsum : α * ⟪r, a⟫_ℝ + β * ⟪r, b⟫_ℝ = 1 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hq, hrq, hq1]
  have hra1 : ⟪r, a⟫_ℝ = 1 := by nlinarith
  have hrb1 : ⟪r, b⟫_ℝ = 1 := by nlinarith
  have hrn : φ.dualNorm r = 1 := by
    refine le_antisymm hr1 ?_
    have := inner_le_dualNorm_mul (φ := φ) r a
    nlinarith [apply_nonneg φ.toSeminorm a, dualNorm_nonneg (φ := φ) r]
  have hφa : φ a = 1 := by
    have := inner_le_dualNorm_mul (φ := φ) r a
    rw [hrn, one_mul, hra1] at this
    linarith
  have hφb : φ b = 1 := by
    have := inner_le_dualNorm_mul (φ := φ) r b
    rw [hrn, one_mul, hrb1] at this
    linarith
  have hab : a ≠ b := by
    rintro rfl
    have hqa : q = a := by rw [← hq, ← add_smul, hαβ, one_smul]
    exact hne hqa.symm hqa.symm
  have haS : a ∈ subdiff φ.dualNorm r := by rw [subdiff_dualNorm_eq hrn]; exact ⟨hφa, hra1⟩
  have hbS : b ∈ subdiff φ.dualNorm r := by rw [subdiff_dualNorm_eq hrn]; exact ⟨hφb, hrb1⟩
  have hrN : r ∈ φ.cornerSet := ⟨hrn, fun hsub => hab (hsub haS hbS)⟩
  have haQ : a ∈ φ.facetCone r := by rw [mem_facetCone_iff, real_inner_comm, hra1, hφa]
  have hbQ : b ∈ φ.facetCone r := by rw [mem_facetCone_iff, real_inner_comm, hrb1, hφb]
  have hcab : cross a b ≠ 0 := fun h => hab (eq_of_cross_eq_zero_of_inner_eq_one h hra1 hrb1)
  -- the open cone spanned by two vectors of `𝒬_r` lies in `int(𝒬_r)`
  have key : ∀ a' b' : Plane, a' ∈ φ.facetCone r → b' ∈ φ.facetCone r → 0 < cross a' b' →
      ∀ α' β' : ℝ, 0 < α' → 0 < β' → α' • a' + β' • b' ∈ interior (φ.facetCone r) := by
    intro a' b' ha' hb' hab' α' β' hα' hβ'
    have hopen : IsOpen {y : Plane | 0 < cross a' y ∧ cross b' y < 0} :=
      (isOpen_lt continuous_const (continuous_cross_right a')).inter
        (isOpen_lt (continuous_cross_right b') continuous_const)
    refine interior_maximal (fun y hy => mem_facetCone_of_cross hrN ha' hb' hab' hy.1.le hy.2.le)
      hopen ⟨?_, ?_⟩
    · have e : cross a' (α' • a' + β' • b') = β' * cross a' b' := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [Set.mem_setOf_eq] at *
      rw [e]; exact mul_pos hβ' hab'
    · have e : cross b' (α' • a' + β' • b') = -(α' * cross a' b') := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e]; exact neg_neg_of_pos (mul_pos hα' hab')
  refine ⟨r, hrN, ?_⟩
  have hx' : x = (φ x * α) • a + (φ x * β) • b := by
    calc x = φ x • q := hxq
      _ = _ := by rw [← hq, smul_add, smul_smul, smul_smul]
  rcases hcab.lt_or_gt with h | h
  · rw [hx', add_comm]
    exact key b a hbQ haQ (by rw [cross_comm]; linarith) _ _ (mul_pos hφx hβ) (mul_pos hφx hα)
  · rw [hx']
    exact key a b haQ hbQ h _ _ (mul_pos hφx hα) (mul_pos hφx hβ)

end PlanarNorm

/-! ### Proposition 2.2 -/

theorem prop22DualBasisStep : Prop22DualBasisStep := by
  intro φ p hp
  have hs : 0 < cross (φ.flatW p) (φ.flatV p) := (PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.2.1
  have hex : ∃ vw : Plane × Plane, ⟪vw.1, φ.flatV p⟫_ℝ = 1 ∧ ⟪vw.2, φ.flatW p⟫_ℝ = 1 ∧
      ⟪vw.1, φ.flatW p⟫_ℝ = 0 ∧ ⟪vw.2, φ.flatV p⟫_ℝ = 0 := by
    refine ⟨((cross (φ.flatW p) (φ.flatV p))⁻¹ • perp (φ.flatW p),
      -(cross (φ.flatW p) (φ.flatV p))⁻¹ • perp (φ.flatV p)), ?_, ?_, ?_, ?_⟩ <;>
      simp only [real_inner_smul_left, ← cross_eq_inner_perp]
    · exact inv_mul_cancel₀ hs.ne'
    · rw [cross_comm (φ.flatW p) (φ.flatV p)]; field_simp
    · simp only [cross]; ring
    · simp only [cross]; ring
  simp only [PlanarNorm.dualFlatV, PlanarNorm.dualFlatW, PlanarNorm.dualFlatBasis, dif_pos hex]
  exact hex.choose_spec

theorem prop22PerpInnerStep : Prop22PerpInnerStep := fun w v => by
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord, cross]
  constructor <;> ring

theorem prop22CoordinatesStep : Prop22CoordinatesStep :=
  prop22CoordinatesStep_of_dualBasisStep prop22DualBasisStep

/-- **Proposition 2.2** (`prop:formula_thing`). -/
theorem prop22 : Prop22Stmt :=
  prop22_of_steps prop22CoordinatesStep prop22PerpInnerStep

/-! ### Proposition 2.3 -/

theorem prop23FlatDualConeStep : Prop23FlatDualConeStep := by
  intro φ p ξ
  constructor
  · intro h
    obtain ⟨hw, hv⟩ := PlanarNorm.inner_nonpos_of_mem_flatDualCone h
    rw [inner_neg_left, neg_nonpos] at hw hv
    exact ⟨hv, hw⟩
  · rintro ⟨hv, hw⟩
    exact PlanarNorm.mem_flatDualCone_of_inner_nonpos (by rw [inner_neg_left, neg_nonpos]; exact hw)
      (by rw [inner_neg_left, neg_nonpos]; exact hv)

theorem prop23FacetConeStep : Prop23FacetConeStep := by
  intro φ p hp x
  obtain ⟨h1, h2, h3, h4⟩ := prop22DualBasisStep φ p hp
  rw [(PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.2.2]
  constructor
  · rintro ⟨c, d, hc, hd, rfl⟩
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm (φ.dualFlatV p) (φ.flatV p),
      real_inner_comm (φ.dualFlatV p) (φ.flatW p), real_inner_comm (φ.dualFlatW p) (φ.flatV p),
      real_inner_comm (φ.dualFlatW p) (φ.flatW p), h1, h2, h3, h4]
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    refine ⟨⟪x, φ.dualFlatV p⟫_ℝ, -⟪x, φ.dualFlatW p⟫_ℝ, ha, neg_nonneg.2 hb, ?_⟩
    rw [neg_smul, sub_neg_eq_add]
    exact prop22CoordinatesStep φ p hp x

theorem prop23InteriorStep : Prop23InteriorStep := by
  intro S T h ξ
  have hS : S = negPerpHomeomorph ⁻¹' T := by
    ext η
    rw [Set.mem_preimage, negPerpHomeomorph_apply, ← h, neg_neg]
  rw [hS, ← negPerpHomeomorph.preimage_interior, Set.mem_preimage, negPerpHomeomorph_apply, neg_neg]

/-- **Proposition 2.3** (`prop:key-duality`). -/
theorem prop23 : Prop23KeyDualityStmt :=
  prop23_of_steps prop22 prop23FlatDualConeStep prop23FacetConeStep prop23InteriorStep

/-! ### Proposition 2.4 -/

theorem prop24PositiveTermStep : Prop24PositiveTermStep := by
  intro φ p hp ξ h
  have hU : ∀ η : Plane, ⟪η, φ.flatW p⟫_ℝ < 0 → ⟪η, φ.flatV p⟫_ℝ < 0 →
      η ∈ interior (φ.flatDualCone p) := by
    intro η hw hv
    have hopen : IsOpen ({η : Plane | ⟪η, φ.flatW p⟫_ℝ < 0} ∩ {η : Plane | ⟪η, φ.flatV p⟫_ℝ < 0}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    exact interior_maximal (fun ζ hζ => PlanarNorm.mem_flatDualCone_of_inner_nonpos hζ.1.le hζ.2.le)
      hopen ⟨hw, hv⟩
  rcases mul_pos_iff.1 h with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · right
    rw [Set.mem_neg]
    exact hU _ (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith)
  · exact Or.inl (hU ξ hw hv)

theorem prop24ConeExtremeStep : Prop24ConeExtremeStep := by
  intro φ p hp
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨⟨a, ha, e, he, rfl⟩, hx⟩
  have hu : perp p ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_perp, norm_ne_zero_iff]
    exact PlanarNorm.ne_zero_of_dualNorm_eq_one hp.1
  have hup : ⟪perp p, p⟫_ℝ = 0 := inner_perp_self p
  obtain ⟨t, ht, h1, h2⟩ := exists_pos_add_sub_mem (mem_interior_iff_mem_nhds.1 hx) (perp p)
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_smul, zero_add] at h1
    rw [zero_smul, zero_sub] at h2
    exact smul_ne_zero ht.ne' hu (PlanarNorm.eq_zero_of_mem_facetCone_of_neg_mem h1 h2)
  · -- `e ± c p^⊥` lie on the facet `{φ = φ(e)} ∩ 𝒬_p`, with midpoint `e`
    rw [PlanarNorm.extremeSet, mem_extremePoints] at he
    have hx' : a • e ∈ φ.facetCone p := interior_subset hx
    have he𝒬 : e ∈ φ.facetCone p := by
      have := PlanarNorm.smul_mem_facetCone (inv_nonneg.2 ha) hx'
      rwa [smul_smul, inv_mul_cancel₀ ha'.ne', one_smul] at this
    have hc : 0 < a⁻¹ * t := mul_pos (inv_pos.2 ha') ht
    have hy1 : e + (a⁻¹ * t) • perp p ∈ φ.facetCone p := by
      have := PlanarNorm.smul_mem_facetCone (inv_nonneg.2 ha) h1
      rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul] at this
    have hy2 : e - (a⁻¹ * t) • perp p ∈ φ.facetCone p := by
      have := PlanarNorm.smul_mem_facetCone (inv_nonneg.2 ha) h2
      rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul] at this
    have hball : ∀ y ∈ φ.facetCone p, ⟪y, p⟫_ℝ = ⟪e, p⟫_ℝ → y ∈ {z : Plane | φ z ≤ 1} := by
      intro y hy hyp
      show φ y ≤ 1
      rw [← PlanarNorm.mem_facetCone_iff.1 hy, hyp, PlanarNorm.mem_facetCone_iff.1 he𝒬]
      exact he.1
    have hi1 : ⟪e + (a⁻¹ * t) • perp p, p⟫_ℝ = ⟪e, p⟫_ℝ := by
      rw [inner_add_left, real_inner_smul_left, hup, mul_zero, add_zero]
    have hi2 : ⟪e - (a⁻¹ * t) • perp p, p⟫_ℝ = ⟪e, p⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, hup, mul_zero, sub_zero]
    have hseg : e ∈ openSegment ℝ (e + (a⁻¹ * t) • perp p) (e - (a⁻¹ * t) • perp p) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    obtain ⟨h1', -⟩ := he.2 _ (hball _ hy1 hi1) _ (hball _ hy2 hi2) hseg
    exact smul_ne_zero hc.ne' hu (by simpa using h1')

theorem prop24DecompositionStep : Prop24DecompositionStep := by
  intro φ
  refine (Set.eq_univ_of_forall fun x => ?_).symm
  by_cases hx : x ∈ coneOf φ.extremeSet
  · exact Or.inl hx
  · obtain ⟨p, hp, hxp⟩ := PlanarNorm.exists_mem_interior_facetCone_of_notMem_coneOf hx
    exact Or.inr (Set.mem_iUnion₂.2 ⟨p, hp, interior_subset hxp⟩)

theorem prop24FacetBoundaryStep : Prop24FacetBoundaryStep := by
  rintro φ p hp x ⟨hx, hxi⟩
  by_contra hc
  obtain ⟨q, -, hxq⟩ := PlanarNorm.exists_mem_interior_facetCone_of_notMem_coneOf hc
  exact hxi (PlanarNorm.eq_of_mem_facetCone_of_mem_interior hp hx hxq ▸ hxq)

theorem prop24InteriorDualStep : Prop24InteriorDualStep := by
  intro φ p hp η hη
  have hb := PlanarNorm.isFlatConeBasis_flatW_flatV hp
  have key : ∀ u : Plane, ‖u‖ = 1 → (∀ ζ ∈ φ.flatDualCone p, ⟪ζ, u⟫_ℝ ≤ 0) → ⟪η, u⟫_ℝ < 0 := by
    intro u hu hle
    obtain ⟨t, ht, h1, -⟩ := exists_pos_add_sub_mem (mem_interior_iff_mem_nhds.1 hη) u
    have := hle _ h1
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at this
    linarith
  exact ⟨key _ hb.2.1 fun ζ hζ => (PlanarNorm.inner_nonpos_of_mem_flatDualCone hζ).2,
    key _ hb.1 fun ζ hζ => (PlanarNorm.inner_nonpos_of_mem_flatDualCone hζ).1⟩

/-- **Proposition 2.4** (`prop:noncoercive`). -/
theorem prop24 : Prop24NoncoerciveStmt :=
  prop24_of_steps prop23 prop24PositiveTermStep prop24ConeExtremeStep prop24DecompositionStep
    prop24FacetBoundaryStep prop24InteriorDualStep

/-- **Proposition 2.6**: `H̄_φ` is finite and continuous; from
Propositions 2.3 and 2.4 via `prop26_of_prop23_prop24`. -/
theorem prop26 : Prop26ContinuityStmt :=
  prop26_of_prop23_prop24 prop23 prop24

end ParetoPeeling
