import ParetoPeeling.Steps.Sec2.Prop22

/-! # Steps of the proof of Proposition 2.3 (`prop:key-duality`)

The proof of Proposition 2.3 is split into three steps; the
reduction `prop23_of_steps` combines them with Proposition 2.2 (`Prop22Stmt`, eq. `eq:planar_thing`) and
`w_p × v_p > 0` (eq. `eq:normball-facets`, `PlanarNorm.isFlatConeBasis_flatW_flatV`):

* `Prop23FlatDualConeStep` ("by definition of `Q_p`"): `-ξ ∈ Q_p^*` iff `⟨ξ, v_p⟩ ≥ 0` and
  `⟨ξ, w_p⟩ ≥ 0`;
* `Prop23FacetConeStep` ("by definition of `𝒬_p`", i.e. eq. `eq:normball-facets`
  `𝒬_p = {c v_p - d w_p | c, d ≥ 0}` read in the coordinates `eq:coordinates`): for `p ∈ 𝒩*`, `x ∈ 𝒬_p` iff
  `⟨x, v_p^*⟩ ≥ 0` and `⟨x, w_p^*⟩ ≤ 0`;
* `Prop23InteriorStep` ("the previous argument works just as well if the interiors are considered
  instead"): a correspondence `-ξ ∈ S ↔ ξ^⊥ ∈ T` passes to the interiors (`ξ ↦ (-ξ)^⊥` is a linear
  homeomorphism of `ℝ²`).
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- **Step of Proposition 2.3**: `-ξ ∈ Q_p^*` iff `⟨ξ, v_p⟩ ≥ 0` and `⟨ξ, w_p⟩ ≥ 0`
(for every `p`, `Q_p` being the cone spanned by `w_p, v_p`). -/
def Prop23FlatDualConeStep : Prop :=
  ∀ (φ : PlanarNorm) (p ξ : Plane),
    -ξ ∈ φ.flatDualCone p ↔ 0 ≤ ⟪ξ, φ.flatV p⟫_ℝ ∧ 0 ≤ ⟪ξ, φ.flatW p⟫_ℝ

/-- **Step of Proposition 2.3** (with eq. `eq:normball-facets` and `eq:coordinates`): for `p ∈ 𝒩*`,
`x ∈ 𝒬_p` iff `⟨x, v_p^*⟩ ≥ 0` and `⟨x, w_p^*⟩ ≤ 0`. -/
def Prop23FacetConeStep : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ x : Plane,
    x ∈ φ.facetCone p ↔ 0 ≤ ⟪x, φ.dualFlatV p⟫_ℝ ∧ ⟪x, φ.dualFlatW p⟫_ℝ ≤ 0

/-- **Step of Proposition 2.3**: the correspondence `-ξ ∈ S ↔ ξ^⊥ ∈ T` (for all `ξ`) passes to
the interiors. -/
def Prop23InteriorStep : Prop :=
  ∀ S T : Set Plane, (∀ ξ : Plane, -ξ ∈ S ↔ perp ξ ∈ T) →
    ∀ ξ : Plane, -ξ ∈ interior S ↔ perp ξ ∈ interior T

/-- **Proposition 2.3** from its steps: `-ξ ∈ Q_p^*` iff `⟨ξ, v_p⟩, ⟨ξ, w_p⟩ ≥ 0` iff (by
`eq:planar_thing` and `w_p × v_p > 0`) `⟨ξ^⊥, v_p^*⟩ ≥ 0 ≥ ⟨ξ^⊥, w_p^*⟩` iff `ξ^⊥ ∈ 𝒬_p`; then the interiors. -/
theorem prop23_of_steps (h22 : Prop22Stmt) (hQ : Prop23FlatDualConeStep) (hF : Prop23FacetConeStep)
    (hI : Prop23InteriorStep) : Prop23KeyDualityStmt := by
  intro φ p hp
  have hs : 0 < cross (φ.flatW p) (φ.flatV p) := (PlanarNorm.isFlatConeBasis_flatW_flatV hp).2.2.1
  have hi : 0 < (cross (φ.flatW p) (φ.flatV p))⁻¹ := inv_pos.2 hs
  have h1 : ∀ ξ : Plane, -ξ ∈ φ.flatDualCone p ↔ perp ξ ∈ φ.facetCone p := by
    intro ξ
    obtain ⟨e1, e2, -⟩ := h22 φ ξ p hp
    rw [hQ, hF φ p hp, e1, e2, neg_mul, neg_nonpos, mul_nonneg_iff_of_pos_left hi,
      mul_nonneg_iff_of_pos_left hi]
    exact and_comm
  exact fun ξ => ⟨h1 ξ, hI _ _ h1 ξ⟩

end ParetoPeeling
