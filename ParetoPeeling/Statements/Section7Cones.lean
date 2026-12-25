import ParetoPeeling.Defs.Section7

/-! # Statements: manipulations of cones (Sections 7.7-7.8)

Statements of Propositions 7.4-7.6 (Section 7.7, "Manipulations of Cones")
and Lemmas 7.8-7.9 (Section 7.8), as `Prop`s, quantified over every norm
`φ : PlanarNorm` as printed. No proofs here.

Notation (see `ParetoPeeling.Defs.Section7`, `ParetoPeeling.Defs.Norm`): `𝒩*` = `φ.cornerSet`,
`𝒬_p` = `φ.facetCone p`, `Q_p` = `φ.flatCone p`, `ℰ̃` = `φ.offFacetExtremeSet`, `N(q)` = `φ.perpCorners q`,
`Q_{±,±}(q)` = `quadrant{Plus,Minus}{Plus,Minus} q`, `A_ζ(q)` = `conicNbhd ζ q`, `Ā_ζ(q)` = its closure,
`B(q, R)` = `Metric.ball q R`, `q^⊥` = `perp q`.

The orientation convention `w_p × v_p > 0` of eq. `eq:normball-facets`, built into `PlanarNorm.flatCone`,
matters for Proposition 7.6: with `𝒬_p = cone{v_p, -w_p}` it forces `v_p` to be the clockwise extreme ray of `𝒬_p`,
and then `Q_p = cone{w_p, v_p}` is the sector adjacent to `𝒬_p` on the clockwise side, as Proposition 7.6 requires.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

namespace PlanarNorm

/-- `(R̄₁, ζ)` are constants as in the conclusion of Proposition 7.5 (`prop:epsilon-choice`)
for the direction `q`: if `q' ∈ B(q, R̄₁) ∩ {φ = 1}` and
`p' ∈ N(q')`, then `𝒬_{p'} ⊆ {v | ⟨v, q^⊥⟩ ≥ 0}` and `𝒬_{p'} ∩ Ā_ζ(q) = {0}`.
Positivity of `R̄₁` and `ζ` is not included; Proposition 7.5 asserts it separately. -/
def IsEpsilonChoice (φ : PlanarNorm) (q : Plane) (R₁ ζ : ℝ) : Prop :=
  ∀ q' ∈ Metric.ball q R₁ ∩ {x | φ x = 1}, ∀ p' ∈ φ.perpCorners q',
    φ.facetCone p' ⊆ {v | 0 ≤ ⟪v, perp q⟫_ℝ} ∧ φ.facetCone p' ∩ closure (conicNbhd ζ q) = {0}

end PlanarNorm

/-- **Proposition 7.4** (`P: basic generality`).
For each `q ∈ {φ = 1}`, `#N(q) ≤ 1`. Further, for `q ∈ ℰ̃`, if `p ∈ 𝒩*` is such that `{p, -p} ∩ N(q) = ∅`,
then there is a `• ∈ {(+,+), (-,+), (+,-), (-,-)}` such that `𝒬_p ⊆ Q_•(q)`. -/
def Prop74BasicGeneralityStmt : Prop :=
  ∀ φ : PlanarNorm,
    (∀ q : Plane, φ q = 1 → (φ.perpCorners q).encard ≤ 1) ∧
    ∀ q ∈ φ.offFacetExtremeSet, ∀ p ∈ φ.cornerSet, ({p, -p} : Set Plane) ∩ φ.perpCorners q = ∅ →
      φ.facetCone p ⊆ quadrantPlusPlus q ∨ φ.facetCone p ⊆ quadrantMinusPlus q ∨
        φ.facetCone p ⊆ quadrantPlusMinus q ∨ φ.facetCone p ⊆ quadrantMinusMinus q

/-- **Proposition 7.5** (`prop:epsilon-choice`).
Given `q ∈ ℰ̃`, there are constants `R̄₁(q), ζ(q) > 0` such that if `q' ∈ B(q, R̄₁(q)) ∩ {φ = 1}` and
`p' ∈ N(q')`, then `𝒬_{p'} ⊆ {v ∈ ℝ² | ⟨v, q^⊥⟩ ≥ 0}` and `𝒬_{p'} ∩ Ā_{ζ(q)}(q) = {0}`
(`PlanarNorm.IsEpsilonChoice`). -/
def Prop75EpsilonChoiceStmt : Prop :=
  ∀ φ : PlanarNorm, ∀ q ∈ φ.offFacetExtremeSet,
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∃ ζ : ℝ, 0 < ζ ∧ φ.IsEpsilonChoice q R₁ ζ

/-- **Proposition 7.6** (`P: convexity thing`).
Fix `q ∈ {φ = 1}`, `p ∈ 𝒩*` and `ζ > 0`. If `𝒬_p ⊆ {v ∈ ℝ² | ⟨v, q^⊥⟩ ≥ 0}` and `𝒬_p ∩ Ā_ζ(q) = {0}`, then
`A_ζ(q) ∩ {v ∈ ℝ² | ⟨v, q⟩ ≥ 0} ⊆ Q_p` and `A_ζ(q) ∩ {v ∈ ℝ² | ⟨v, q⟩ ≤ 0} ⊆ -Q_p`.
(The paper gives only a "proof by picture".) -/
def Prop76ConvexityStmt : Prop :=
  ∀ φ : PlanarNorm, ∀ q : Plane, φ q = 1 → ∀ p ∈ φ.cornerSet, ∀ ζ : ℝ, 0 < ζ →
    φ.facetCone p ⊆ {v | 0 ≤ ⟪v, perp q⟫_ℝ} → φ.facetCone p ∩ closure (conicNbhd ζ q) = {0} →
      conicNbhd ζ q ∩ {v | 0 ≤ ⟪v, q⟫_ℝ} ⊆ φ.flatCone p ∧
        conicNbhd ζ q ∩ {v | ⟪v, q⟫_ℝ ≤ 0} ⊆ -φ.flatCone p

/-- **Lemma 7.8** (`lemma:limiting-direction-part`).
Fix `q ∈ ℰ̃` and let `ζ(q) > 0` be the constant from Proposition 7.5. There is an `R̄₂(q) > 0` such that if
`q' ∈ B(q, R̄₂(q)) ∩ {φ = 1}`, then `Q_{+,+}(q') ∩ A_{ζ(q)}(q) ⊆ {v | ⟨v, q⟩ ≥ 0}` and
`Q_{-,+}(q') ∩ A_{ζ(q)}(q) ⊆ {v | ⟨v, q⟩ ≤ 0}`.

"The constant from Proposition 7.5" is rendered as the hypothesis that `ζ > 0` satisfies the conclusion of
Proposition 7.5 for `q` with some `R̄₁ > 0` (`PlanarNorm.IsEpsilonChoice`); the statement is required for every
such `ζ`, which covers whichever choice `ζ(q)` the paper fixes. (The paper's proof uses only
`ζ(q) > 0`.) -/
def Lemma78LimitingDirectionStmt : Prop :=
  ∀ φ : PlanarNorm, ∀ q ∈ φ.offFacetExtremeSet, ∀ ζ : ℝ, 0 < ζ →
    (∃ R₁ : ℝ, 0 < R₁ ∧ φ.IsEpsilonChoice q R₁ ζ) →
      ∃ R₂ : ℝ, 0 < R₂ ∧ ∀ q' ∈ Metric.ball q R₂ ∩ {x | φ x = 1},
        quadrantPlusPlus q' ∩ conicNbhd ζ q ⊆ {v | 0 ≤ ⟪v, q⟫_ℝ} ∧
          quadrantMinusPlus q' ∩ conicNbhd ζ q ⊆ {v | ⟪v, q⟫_ℝ ≤ 0}

/-- **Lemma 7.9** (`lemma:convex-thing`).
If `q ∈ ℝ² \ {0}` and there are points `y^{+,+}, y^{-,+}, y^{+,-}, y^{-,-} ∈ ℝ²` such that
`y^• ∈ int(Q_•(q))` for each `• ∈ {(+,+), (-,+), (+,-), (-,-)}`, then
`0 ∈ int(conv(y^{+,+}, y^{-,+}, y^{+,-}, y^{-,-}))`.
The statement involves no norm `φ` (the auxiliary norm `φ_q` appears only in the proof). -/
def Lemma79ConvexThingStmt : Prop :=
  ∀ q : Plane, q ≠ 0 → ∀ yPP yMP yPM yMM : Plane,
    yPP ∈ interior (quadrantPlusPlus q) → yMP ∈ interior (quadrantMinusPlus q) →
      yPM ∈ interior (quadrantPlusMinus q) → yMM ∈ interior (quadrantMinusMinus q) →
        (0 : Plane) ∈ interior (convexHull ℝ {yPP, yMP, yPM, yMM})

end ParetoPeeling
