import ParetoPeeling.Steps.Sec7.Prop75

/-! # Steps of the proof of Proposition 7.6 (`P: convexity thing`)

Proposition 7.6 has no written proof: the paper gives a
"proof by picture" (Figure `fig:cone-proof`). This file supplies a complete argument.

For `p ∈ 𝒩*`, `𝒬_p = cone{v_p, -w_p}` and `Q_p = cone{w_p, v_p} = {x | v_p × x ≤ 0, w_p × x ≥ 0}`
(`PlanarNorm.flatCone_eq_setOf_cross`; the orientation `w_p × v_p > 0` of eq. `eq:normball-facets`
makes `Q_p` the sector adjacent to `𝒬_p` across the ray `ℝ₊ v_p`). Write `α = ⟨·, q⟩`, `β = ⟨·, q^⊥⟩`.

* `Prop76ExtremeRayStep`: the hypotheses `𝒬_p ⊆ {β ≥ 0}` and `𝒬_p ∩ Ā_ζ(q) = {0}` place the two extreme rays
  `v_p` and `-w_p` of `𝒬_p` strictly above the closed double cone `Ā_ζ(q) = {|β| ≤ ζ |α|}`
  (`closure_conicNbhd`): `ζ |α(v_p)| < β(v_p)` and `ζ |α(w_p)| < -β(w_p)`.
* `Prop76SectorStep`: then every `x ∈ A_ζ(q)` with `α(x) ≥ 0` satisfies `v_p × x < 0 < w_p × x`, by Lagrange's
  identity `|q|² (a × x) = α(a) β(x) - β(a) α(x)` (`inner_mul_inner_perp_sub`); so `x ∈ Q_p`.
* `Prop76SymmetryStep`: `A_ζ(q) = -A_ζ(q)`, which turns the half `{α ≤ 0}` into the half `{α ≥ 0}` and gives
  the inclusion into `-Q_p`.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- **Step of Proposition 7.6** (Figure `fig:cone-proof`):
under the hypotheses of Proposition 7.6, the extreme rays `v_p` and `-w_p` of `𝒬_p` lie strictly above the
closed double cone `Ā_ζ(q)`: `ζ |⟨v_p, q⟩| < ⟨v_p, q^⊥⟩` and `ζ |⟨w_p, q⟩| < -⟨w_p, q^⊥⟩`. -/
def Prop76ExtremeRayStep : Prop :=
  ∀ φ : PlanarNorm, ∀ q : Plane, φ q = 1 → ∀ p ∈ φ.cornerSet, ∀ ζ : ℝ, 0 < ζ →
    φ.facetCone p ⊆ {v | 0 ≤ ⟪v, perp q⟫_ℝ} → φ.facetCone p ∩ closure (conicNbhd ζ q) = {0} →
      ζ * |⟪φ.flatV p, q⟫_ℝ| < ⟪φ.flatV p, perp q⟫_ℝ ∧ ζ * |⟪φ.flatW p, q⟫_ℝ| < -⟪φ.flatW p, perp q⟫_ℝ

/-- **Step of Proposition 7.6** (Figure `fig:cone-proof`):
if the extreme rays `v_p`, `-w_p` of `𝒬_p` lie strictly above `Ā_ζ(q)`, then
`A_ζ(q) ∩ {v | ⟨v, q⟩ ≥ 0} ⊆ Q_p`. -/
def Prop76SectorStep : Prop :=
  ∀ φ : PlanarNorm, ∀ q : Plane, q ≠ 0 → ∀ p ∈ φ.cornerSet, ∀ ζ : ℝ,
    ζ * |⟪φ.flatV p, q⟫_ℝ| < ⟪φ.flatV p, perp q⟫_ℝ → ζ * |⟪φ.flatW p, q⟫_ℝ| < -⟪φ.flatW p, perp q⟫_ℝ →
      conicNbhd ζ q ∩ {v | 0 ≤ ⟪v, q⟫_ℝ} ⊆ φ.flatCone p

/-- **Step of Proposition 7.6**: `A_ζ(q)` is symmetric, so
`A_ζ(q) ∩ {v | ⟨v, q⟩ ≤ 0} ⊆ -(A_ζ(q) ∩ {v | ⟨v, q⟩ ≥ 0})`. -/
def Prop76SymmetryStep : Prop :=
  ∀ (ζ : ℝ) (q : Plane), conicNbhd ζ q ∩ {v | ⟪v, q⟫_ℝ ≤ 0} ⊆ -(conicNbhd ζ q ∩ {v | 0 ≤ ⟪v, q⟫_ℝ})

/-- Proposition 7.6 from its steps. -/
theorem prop76_of_steps (hE : Prop76ExtremeRayStep) (hS : Prop76SectorStep) (hN : Prop76SymmetryStep) :
    Prop76ConvexityStmt := by
  intro φ q hq p hp ζ hζ hU hA
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact zero_ne_one hq
  obtain ⟨hv, hw⟩ := hE φ q hq p hp ζ hζ hU hA
  have hsec := hS φ q hq0 p hp ζ hv hw
  refine ⟨hsec, fun x hx => ?_⟩
  have hx' := hN ζ q hx
  rw [Set.mem_neg] at hx' ⊢
  exact hsec hx'

end ParetoPeeling
