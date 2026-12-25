import ParetoPeeling.Defs.Norm

/-! # The directions and cones of Sections 7.6-7.8

Objects used in the proof of Lemma `lemma:degenerate-directions-dual-2` (Sections 7.6-7.8), for a norm `φ : PlanarNorm` on `ℝ²`:

* `PlanarNorm.offFacetExtremeSet` — the set `ℰ̃ = ℰ \ ⋃_{p ∈ 𝒩*} 𝒬_p` (eq. `eq:tilde-E`);
* `quadrantPlusPlus`, `quadrantMinusPlus`, `quadrantPlusMinus`, `quadrantMinusMinus` — the quadrants
  `Q_{±,±}(v)` of the frame `{v, v^⊥}` (eq. `eq:plus-minus-cones`);
* `conicNbhd` — the double cone `A_ε(v)` around the line `ℝ v` (eq. `eq:plus-minus-cones`);
* `lowerRect` — the rectangle `D^v_-[a, b]`;
* `PlanarNorm.perpCorners` — the set `N(q)` of corner points `p ∈ 𝒩*` with `q^⊥ ∈ int(𝒬_p)`.

Here `v^⊥ = perp v = (-v₂, v₁)` and `𝒬_p`, `Q_p` are `PlanarNorm.facetCone`,
`PlanarNorm.flatCone`.
-/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- The quadrant `Q_{+,+}(v) = {v' ∈ ℝ² | ⟨v', v⟩ ≥ 0, ⟨v', v^⊥⟩ ≥ 0}` (eq. `eq:plus-minus-cones`).
-/
def quadrantPlusPlus (v : Plane) : Set Plane :=
  {v' | 0 ≤ ⟪v', v⟫_ℝ ∧ 0 ≤ ⟪v', perp v⟫_ℝ}

/-- The quadrant `Q_{-,+}(v) = {v' ∈ ℝ² | ⟨v', v⟩ ≤ 0, ⟨v', v^⊥⟩ ≥ 0}` (eq. `eq:plus-minus-cones`).
-/
def quadrantMinusPlus (v : Plane) : Set Plane :=
  {v' | ⟪v', v⟫_ℝ ≤ 0 ∧ 0 ≤ ⟪v', perp v⟫_ℝ}

/-- The quadrant `Q_{+,-}(v) = {v' ∈ ℝ² | ⟨v', v⟩ ≥ 0, ⟨v', v^⊥⟩ ≤ 0}` (eq. `eq:plus-minus-cones`).
-/
def quadrantPlusMinus (v : Plane) : Set Plane :=
  {v' | 0 ≤ ⟪v', v⟫_ℝ ∧ ⟪v', perp v⟫_ℝ ≤ 0}

/-- The quadrant `Q_{-,-}(v) = {v' ∈ ℝ² | ⟨v', v⟩ ≤ 0, ⟨v', v^⊥⟩ ≤ 0}` (eq. `eq:plus-minus-cones`).
-/
def quadrantMinusMinus (v : Plane) : Set Plane :=
  {v' | ⟪v', v⟫_ℝ ≤ 0 ∧ ⟪v', perp v⟫_ℝ ≤ 0}

/-- The open double cone `A_ε(v) = {v' ∈ ℝ² | |⟨v', v^⊥⟩| < ε |⟨v', v⟩|}` around the line `ℝ v`
(eq. `eq:plus-minus-cones`). The origin never belongs to it.
The paper's `Ā_ε(v)` is the closure `closure (conicNbhd ε v)`. -/
def conicNbhd (ε : ℝ) (v : Plane) : Set Plane :=
  {v' | |⟪v', perp v⟫_ℝ| < ε * |⟪v', v⟫_ℝ|}

/-- The rectangle `D^v_-[a, b] = {v' ∈ ℝ² | -a ≤ ‖v^⊥‖⁻¹ ⟨v', v^⊥⟩ ≤ 0, ‖v‖⁻¹ |⟨v', v⟩| ≤ b}`,
for `a, b > 0`.

The paper uses it for `v = q ∈ ℰ̃` (Lemma `lemma:reduced-planar-growth`) and for `v = q'` close to such
a `q` (Lemma `lemma:special-planar-growth`), so `v ≠ 0` there. For `v = 0` Lean's `0⁻¹ = 0` would give
the junk value `Set.univ` (when `a, b ≥ 0`); a statement using `lowerRect v` must guarantee `v ≠ 0`.
The variant `D^q[μ, μ]` without the subscript `-` is not defined in the paper. -/
noncomputable def lowerRect (v : Plane) (a b : ℝ) : Set Plane :=
  {v' | -a ≤ ‖perp v‖⁻¹ * ⟪v', perp v⟫_ℝ ∧ ‖perp v‖⁻¹ * ⟪v', perp v⟫_ℝ ≤ 0 ∧
    ‖v‖⁻¹ * |⟪v', v⟫_ℝ| ≤ b}

namespace PlanarNorm

variable (φ : PlanarNorm)

/-- The set `ℰ̃ = ℰ \ ⋃_{p ∈ 𝒩*} 𝒬_p` of extreme points of the unit ball `{φ ≤ 1}` lying in no facet cone
(eq. `eq:tilde-E`). It is empty when `φ` is polyhedral (a remark of the paper in Section 7.6);
that is a claim, not part of this definition. -/
def offFacetExtremeSet : Set Plane :=
  φ.extremeSet \ ⋃ p ∈ φ.cornerSet, φ.facetCone p

/-- The set `N(q) = {p ∈ 𝒩* | q^⊥ ∈ int(𝒬_p)}`.

The paper introduces `N(q)` for `q ∈ {φ = 1}`; the formula makes sense for every `q ∈ ℝ²`, and every statement
using it restricts `q` to `{φ = 1}`. -/
def perpCorners (q : Plane) : Set Plane :=
  {p | p ∈ φ.cornerSet ∧ perp q ∈ interior (φ.facetCone p)}

end PlanarNorm

end ParetoPeeling
