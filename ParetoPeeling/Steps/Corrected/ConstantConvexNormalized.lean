import ParetoPeeling.Steps.Corrected.ConstantConvexHomogeneity

/-! # Unit-Hamiltonian representation of the support envelope -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The infimum in the envelope may be taken over unit square-root
Hamiltonian covectors, with no quotient in the support gap. -/
theorem constantConvexEnvelope_eq_normalized (φ : PlanarNorm) (U : Set Plane)
    (c : ℝ) (x : Plane) :
    constantConvexEnvelope φ U c x = Real.sqrt c *
      sInf ((fun p : Plane => constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ) ''
        {p | Real.sqrt (φ.effHamiltonian p) = 1}) := by
  unfold constantConvexEnvelope
  congr 2
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, heq⟩ := exists_normalized_support_covector φ (closure U) x p hp
    exact ⟨q, hq, heq⟩
  · rintro ⟨p, hp, rfl⟩
    change Real.sqrt (φ.effHamiltonian p) = 1 at hp
    have hpos : 0 < φ.effHamiltonian p := Real.sqrt_pos.mp (by rw [hp]; norm_num)
    exact ⟨p, hpos, by simp [hp]⟩

end ParetoPeeling
