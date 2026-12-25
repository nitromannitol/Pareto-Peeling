import ParetoPeeling.Defs.Norm
import ParetoPeeling.Defs.Pareto

/-! # Compatibility of a Pareto efficient domain with a norm (Definition 4.3)

`IsCompatible φ U` is Definition 4.3 (`def:compatible`): for every
boundary point `x₀ ∈ ∂U` there are a convex cone `Q̃ ∈ 𝒞(U, x₀)` supporting `U` at `x₀` (`supportingCones`) and a corner point `p ∈ 𝒩*` (`PlanarNorm.cornerSet`) whose flat cone `Q_p`
(`PlanarNorm.flatCone`, eq. `eq:normball-flat-cones`) satisfies `Q_p ⊆ Q̃`.

The reformulation (`𝒞(U, x₀) ∩ {𝒬_p | p ∈ 𝒩*} ≠ ∅`, with the facet cones `𝒬_p`) is NOT used:
it is a claim of the paper, and not a visibly equivalent one. The definition below is the literal one.
-/

namespace ParetoPeeling

/-- A set `U ⊆ ℝ²` is **compatible** with the norm `φ` (Definition 4.3, `def:compatible`):
for each `x₀ ∈ ∂U` there are a convex cone `Q̃ ∈ 𝒞(U, x₀)`
(`supportingCones`) and a `p ∈ 𝒩*` (`PlanarNorm.cornerSet`) such that `Q_p ⊆ Q̃`, where
`Q_p` is the flat cone `PlanarNorm.flatCone φ p` (eq. `eq:normball-flat-cones`).

The paper defines compatibility for Pareto efficient sets (`IsParetoEfficient`); every result using it (Theorem
`theorem:pareto-convergence`; Corollary `cor:compatible-counterexample`; Lemma
`lemma:boundary-continuity`; Proposition `prop:polyhedral-compatibility`) states that
`U` is open, bounded and Pareto efficient as separate hypotheses, so they are not part of this predicate. -/
def IsCompatible (φ : PlanarNorm) (U : Set Plane) : Prop :=
  ∀ x₀ ∈ frontier U, ∃ Q ∈ supportingCones U x₀, ∃ p ∈ φ.cornerSet, φ.flatCone p ⊆ Q

end ParetoPeeling
