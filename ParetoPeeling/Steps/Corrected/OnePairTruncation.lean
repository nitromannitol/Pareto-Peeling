import ParetoPeeling.Proofs.Sec4.Prop43Conditional

/-! # Truncation of finite peeling heights

The bound uses only sampled points above the truncation level in the closed backward
flat cone. It holds for every query point, including points in the sampled set.
-/

open Set

namespace ParetoPeeling

/-- Truncating at level `L` leaves a chain of points of height at least `L` in the
backward flat cone. -/
theorem height_le_add_onePair_chain {φ : PlanarNorm} {A : Set Plane} (hA : A.Finite)
    {p : Plane} (hp : p ∈ φ.cornerSet) (L : ℕ) (x : Plane) :
    height φ A x ≤ L + qLongestChain (φ.flatCone p)
      (A ∩ {z | (L : ℕ∞) ≤ height φ A z} ∩ {z | ConeLE (φ.flatCone p) z x}) := by
  refine (height_le_add_qndsDepth hA hp L x).trans ?_
  gcongr
  refine (Prop43Conditional.qndsDepth_le_qLongestChain_inter hp _ x).trans ?_
  apply qLongestChain_mono
  rintro z ⟨⟨hzA, hzL⟩, hzx⟩
  exact ⟨⟨hzA, Prop43Conditional.coe_le_height_of_mem_interior_peel hzL⟩, hzx⟩

end ParetoPeeling
