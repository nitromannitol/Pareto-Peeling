import ParetoPeeling.Proofs.Sec2.Durier
import ParetoPeeling.Steps.Sec4.Prop41
import ParetoPeeling.Proofs.Sec4.BoundaryContinuity

/-! # Outward-chain bound for Pareto peeling

The finite-cloud estimate is the deterministic starting point for the
supporting-line upper bound. It uses the cone-cover theorem and the localized
nondominated-sorting chain bound, with the opposite flat cone for sorting.
-/

open Set
open scoped Pointwise

namespace ParetoPeeling

/-- A finite cloud's height at `x` is bounded by the longest chain in the
outward flat cone based at `x`. This holds simultaneously for every `x` and
does not require general position of the cloud or of the query point. -/
theorem height_le_outward_flatCone_chain {φ : PlanarNorm} {A : Set Plane}
    (hA : A.Finite) {p : Plane} (hp : p ∈ φ.cornerSet) (x : Plane) :
    height φ A x ≤ qLongestChain (φ.flatCone p) (A ∩ (x +ᵥ φ.flatCone p)) := by
  exact ((prop41 thm21) φ A hA (-p) (PlanarNorm.neg_mem_cornerSet_iff.mpr hp) x).trans
    (lemma43DepthConeChainStep_holds φ p hp A x)

/-- The same estimate in the coordinates of the flat cone, where chains are
ordered coordinatewise and the box longest-chain input applies. -/
theorem height_le_outward_coordinate_chain {φ : PlanarNorm} {A : Set Plane}
    (hA : A.Finite) {p : Plane} (hp : p ∈ φ.cornerSet) (x : Plane) :
    height φ A x ≤ longestChain (qLinearMap (φ.flatW p) (φ.flatV p) ''
      (A ∩ (x +ᵥ φ.flatCone p))) := by
  rw [← lemma42ChainChangeOfVariablesStep_holds φ p hp]
  exact height_le_outward_flatCone_chain hA hp x

end ParetoPeeling
