import ParetoPeeling.Statements.Section2
import ParetoPeeling.Steps.Sec2.Prop26

/-! # Steps of the proof of Proposition 2.2 (`prop:formula_thing`)

The proof of Proposition 2.2 is split into three steps:

* `Prop22DualBasisStep`: for `p ∈ 𝒩*` the chosen pair `(v_p^*, w_p^*)` satisfies the defining
  relations `⟨v_p^*, v_p⟩ = ⟨w_p^*, w_p⟩ = 1`, `⟨v_p^*, w_p⟩ = ⟨w_p^*, v_p⟩ = 0` ("these are well-defined since the
  pairs `(w_p, v_p)` are themselves bases");
* `Prop22CoordinatesStep` (eq. `eq:coordinates`): `ξ = ⟨ξ, v_p^*⟩ v_p + ⟨ξ, w_p^*⟩ w_p`;
  it follows from `Prop22DualBasisStep` (`prop22CoordinatesStep_of_dualBasisStep`);
* `Prop22PerpInnerStep`: `⟨w_p^⊥, v_p⟩ = -⟨v_p^⊥, w_p⟩ = w_p × v_p`.

The reduction `prop22_of_steps` is the printed computation: `eq:coordinates` applied to `ξ^⊥`,
`(ξ^⊥)^⊥ = -ξ` and `⟨v_p^⊥, v_p⟩ = 0` give `⟨ξ, v_p⟩ = -⟨ξ^⊥, w_p^*⟩⟨w_p^⊥, v_p⟩` and
`⟨ξ, w_p⟩ = -⟨ξ^⊥, v_p^*⟩⟨v_p^⊥, w_p⟩`, whence `eq:planar_thing` and `eq:duality`.

This file imports `ParetoPeeling.Steps.Sec2.Prop26` only for its elementary lemmas on `perp`, `Q_p^*` and `𝒬_p`
(`ParetoPeeling.perp_neg`, `PlanarNorm.inner_nonpos_of_mem_flatDualCone`,
`PlanarNorm.eq_of_mem_facetCone_of_mem_interior`); no result of Section 2.6 is used.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-! ### Elementary identities for `perp` -/

lemma perp_add_smul (a b : ℝ) (x y : Plane) : perp (a • x + b • y) = a • perp x + b • perp y := by
  rw [plane_ext_iff]; exact ⟨by simp; ring, by simp⟩

lemma perp_perp (x : Plane) : perp (perp x) = -x := by
  rw [plane_ext_iff]; simp

lemma inner_perp_self (x : Plane) : ⟪perp x, x⟫_ℝ = 0 := by
  simp only [inner_eq_coord, perp_zero_coord, perp_one_coord]; ring

/-- `|v_p × w_p| = w_p × v_p > 0` for `p ∈ 𝒩*` (eq. `eq:normball-facets`). -/
lemma PlanarNorm.abs_cross_flatV_flatW {φ : PlanarNorm} {p : Plane} (hp : p ∈ φ.cornerSet) :
    |cross (φ.flatV p) (φ.flatW p)| = cross (φ.flatW p) (φ.flatV p) := by
  rw [cross_comm, abs_neg, abs_of_pos (isFlatConeBasis_flatW_flatV hp).2.2.1]

/-! ### Steps -/

/-- **Step of Proposition 2.2**: for `p ∈ 𝒩*`, the pair `(v_p^*, w_p^*)`
(`PlanarNorm.dualFlatV`, `PlanarNorm.dualFlatW`) is a dual basis of `(v_p, w_p)`. -/
def Prop22DualBasisStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet,
    ⟪φ.dualFlatV p, φ.flatV p⟫_ℝ = 1 ∧ ⟪φ.dualFlatW p, φ.flatW p⟫_ℝ = 1 ∧
      ⟪φ.dualFlatV p, φ.flatW p⟫_ℝ = 0 ∧ ⟪φ.dualFlatW p, φ.flatV p⟫_ℝ = 0

/-- **Step of Proposition 2.2** (eq. `eq:coordinates`): for `p ∈ 𝒩*` and `ξ ∈ ℝ²`,
`ξ = ⟨ξ, v_p^*⟩ v_p + ⟨ξ, w_p^*⟩ w_p`. -/
def Prop22CoordinatesStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ ξ : Plane,
    ξ = ⟪ξ, φ.dualFlatV p⟫_ℝ • φ.flatV p + ⟪ξ, φ.dualFlatW p⟫_ℝ • φ.flatW p

/-- **Step of Proposition 2.2**: `⟨w^⊥, v⟩ = -⟨v^⊥, w⟩ = w × v` (for all `w, v ∈ ℝ²`). -/
def Prop22PerpInnerStep : Prop :=
  ∀ w v : Plane, ⟪perp w, v⟫_ℝ = -⟪perp v, w⟫_ℝ ∧ -⟪perp v, w⟫_ℝ = cross w v

/-- `eq:coordinates` from the relations of the dual basis: the pair `{w_p, v_p}` is a basis
(`w_p × v_p > 0`), and `(w_p × v_p) ξ = (w_p × ξ) v_p - (v_p × ξ) w_p`; pairing with `v_p^*`, `w_p^*` identifies the
coefficients. -/
theorem prop22CoordinatesStep_of_dualBasisStep (hD : Prop22DualBasisStep) : Prop22CoordinatesStep := by
  intro φ p hp ξ
  obtain ⟨h1, h2, h3, h4⟩ := hD φ p hp
  have hs : 0 < cross (φ.flatW p) (φ.flatV p) := (PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.2.1
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ξ = a • φ.flatV p + b • φ.flatW p := by
    refine ⟨(cross (φ.flatW p) (φ.flatV p))⁻¹ * cross (φ.flatW p) ξ,
      -((cross (φ.flatW p) (φ.flatV p))⁻¹ * cross (φ.flatV p) ξ), ?_⟩
    calc ξ = (cross (φ.flatW p) (φ.flatV p))⁻¹ • (cross (φ.flatW p) (φ.flatV p) • ξ) := by
          rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      _ = _ := by rw [cross_smul_eq, smul_sub, smul_smul, smul_smul, neg_smul, sub_eq_add_neg]
  have ha : ⟪ξ, φ.dualFlatV p⟫_ℝ = a := by
    rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (φ.dualFlatV p) (φ.flatV p), real_inner_comm (φ.dualFlatV p) (φ.flatW p), h1, h3]; ring
  have hb : ⟪ξ, φ.dualFlatW p⟫_ℝ = b := by
    rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (φ.dualFlatW p) (φ.flatV p), real_inner_comm (φ.dualFlatW p) (φ.flatW p), h2, h4]; ring
  rw [ha, hb]
  exact hab

/-- **Proposition 2.2** from its steps. -/
theorem prop22_of_steps (hC : Prop22CoordinatesStep) (hX : Prop22PerpInnerStep) : Prop22Stmt := by
  intro φ ξ p hp
  have hs : 0 < cross (φ.flatW p) (φ.flatV p) := (PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.2.1
  obtain ⟨hX1, hX2⟩ := hX (φ.flatW p) (φ.flatV p)
  -- `ξ^⊥ = a v_p + b w_p` with `a = ⟨ξ^⊥, v_p^*⟩`, `b = ⟨ξ^⊥, w_p^*⟩` (`eq:coordinates`)
  have hc := hC φ p hp (perp ξ)
  set a := ⟪perp ξ, φ.dualFlatV p⟫_ℝ
  set b := ⟪perp ξ, φ.dualFlatW p⟫_ℝ
  -- `-ξ = (ξ^⊥)^⊥ = a v_p^⊥ + b w_p^⊥`
  have hξ : -ξ = a • perp (φ.flatV p) + b • perp (φ.flatW p) := by
    rw [← perp_perp ξ, ← perp_add_smul, ← hc]
  -- `⟨ξ, v_p⟩ = -b ⟨w_p^⊥, v_p⟩` and `⟨ξ, w_p⟩ = -a ⟨v_p^⊥, w_p⟩`
  have hv : ⟪ξ, φ.flatV p⟫_ℝ = -(b * cross (φ.flatW p) (φ.flatV p)) := by
    rw [← neg_neg ξ, inner_neg_left, hξ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_perp_self, hX1, hX2]; ring
  have hw : ⟪ξ, φ.flatW p⟫_ℝ = a * cross (φ.flatW p) (φ.flatV p) := by
    rw [← neg_neg ξ, inner_neg_left, hξ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_perp_self, ← hX2]; ring
  rw [PlanarNorm.abs_cross_flatV_flatW hp, hv, hw]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hs.ne']
  · field_simp [hs.ne']
  · field_simp

end ParetoPeeling
