import ParetoPeeling.Steps.Corrected.SharpnessP1SmallError

/-! # Small error for the open-core estimates -/

namespace ParetoPeeling

/-- The additional transition-strip terms can also be made arbitrarily small. -/
theorem sharpnessP1_exists_small_open_core_error (R B κ : ℝ) (hκ : 0 < κ) :
    ∃ ε η δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧
      2 * Real.sqrt (η * ((2*B) * (2*B))) +
        8 * Real.sqrt (ε * (R+1+ε)) + 5*δ < κ := by
  obtain ⟨ε, η, δ, hε, hε1, hη, hη1, hδ, hsmall⟩ :=
    sharpnessP1_exists_small_chain_error R B (κ / 2) (half_pos hκ)
  refine ⟨ε, η, δ, hε, hε1, hη, hη1, hδ, ?_⟩
  have hsqrt := Real.sqrt_nonneg (η * ((2*B) * (2*B)))
  linarith

end ParetoPeeling
