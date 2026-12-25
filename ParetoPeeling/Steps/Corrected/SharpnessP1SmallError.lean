import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothChainUpper

/-! # Choosing the density and transition width -/

namespace ParetoPeeling

/-- The error in the smooth ordered-chain bounds can be made arbitrarily
small by choosing the background density and transition width sufficiently
small. -/
theorem sharpnessP1_exists_small_chain_error (R B κ : ℝ) (hκ : 0 < κ) :
    ∃ ε η δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧
      2 * Real.sqrt (η * ((2*B) * (2*B))) +
        4 * Real.sqrt (ε * (R+1+ε)) + 3*δ < κ := by
  let F : ℝ → ℝ := fun t =>
    2 * Real.sqrt (t * ((2*B) * (2*B))) + 4 * Real.sqrt (t * (R+1+t)) + 3*t
  have hF : ContinuousAt F 0 := by dsimp [F]; fun_prop
  have hF0 : F 0 = 0 := by simp [F]
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.1 hF κ hκ
  let t := min (r / 2) (1 / 2 : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by dsimp [t]; have := min_le_right (r / 2) (1 / 2 : ℝ); linarith
  have htr : t < r := by dsimp [t]; have := min_le_left (r / 2) (1 / 2 : ℝ); linarith
  have h := hnear (show dist t 0 < r by simpa [Real.dist_eq, abs_of_pos ht] using htr)
  rw [hF0, Real.dist_eq, sub_zero] at h
  have hlt : F t < κ := (le_abs_self (F t)).trans_lt h
  exact ⟨t, t, t, ht, ht1, ht, ht1.le, ht, hlt⟩

end ParetoPeeling
