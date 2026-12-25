import ParetoPeeling.Steps.Corrected.ConstantConvexChain

/-! # Reversing a cone order preserves longest-chain length -/

open Set
open scoped Pointwise

namespace ParetoPeeling

/-- A set is a chain for the negative cone exactly when it is a chain for the
original cone: the order of each comparable pair is reversed. -/
theorem isChain_neg_cone_iff (Q C : Set Plane) :
    IsChain (ConeLE (-Q)) C ↔ IsChain (ConeLE Q) C := by
  have hrel (x y : Plane) : ConeLE (-Q) x y ↔ ConeLE Q y x := by
    simp only [ConeLE, mem_neg, neg_sub]
  constructor <;> intro h x hx y hy hxy
  · exact (h hx hy hxy).symm.imp (hrel y x).1 (hrel x y).1
  · exact (h hx hy hxy).symm.imp (hrel x y).2 (hrel y x).2

/-- Reversing the cone order preserves the length of a longest chain. -/
theorem qLongestChain_neg_cone (Q A : Set Plane) :
    qLongestChain (-Q) A = qLongestChain Q A := by
  simp only [qLongestChain, isChain_neg_cone_iff]

/-- The outward-cone chain may be represented in the coordinates of the
opposite cone. This is the orientation used by the simplex chain estimate. -/
theorem height_le_outward_opposite_coordinate_chain {φ : PlanarNorm} {A : Set Plane}
    (hA : A.Finite) {p : Plane} (hp : p ∈ φ.cornerSet) (x : Plane) :
    height φ A x ≤ longestChain (qLinearMap (φ.flatW (-p)) (φ.flatV (-p)) ''
      (A ∩ (x +ᵥ φ.flatCone p))) := by
  have h := height_le_outward_flatCone_chain hA hp x
  rw [← qLongestChain_neg_cone (φ.flatCone p), ← PlanarNorm.flatCone_neg,
    lemma42ChainChangeOfVariablesStep_holds φ (-p) (PlanarNorm.neg_mem_cornerSet_iff.mpr hp)] at h
  exact h

end ParetoPeeling
