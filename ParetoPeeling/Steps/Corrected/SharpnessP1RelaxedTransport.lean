import ParetoPeeling.Steps.Sec7.Lemma73

/-! # Linear changes of variables for upper half-relaxed limits -/

namespace ParetoPeeling

/-- A continuous linear change of variables can only decrease the upper
half-relaxed limit. -/
theorem sharpnessP1_upperHalfRelaxedLimit_comp_le
    (T : Plane →L[ℝ] Plane) (u : ℕ → Plane → ℝ) (x : Plane) :
    upperHalfRelaxedLimit (fun n y => u n (T y)) x ≤ upperHalfRelaxedLimit u (T x) := by
  rw [upperHalfRelaxedLimit_eq_iInf_relaxedSup]
  refine le_iInf₂ fun δ hδ => ?_
  have hK : 0 < ‖T‖ + 1 := by positivity
  refine (upperHalfRelaxedLimit_le_relaxedSup
    (u := fun n y => u n (T y)) (div_pos hδ hK)).trans ?_
  refine iSup₂_le fun n hn => iSup₂_le fun y hy => ?_
  have h1 : ‖T y - T x‖ ≤ ‖T‖ * ‖y - x‖ := by rw [← map_sub]; exact T.le_opNorm _
  have hn' : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have h2 : (‖y - x‖ + (n : ℝ)⁻¹) * (‖T‖ + 1) ≤ δ := (le_div_iff₀ hK).1 hy
  exact coe_le_relaxedSup (u := u) hn (by
    nlinarith [norm_nonneg (y - x), norm_nonneg T, mul_nonneg (norm_nonneg T) hn'])

/-- Upper half-relaxed limits commute with an invertible linear coordinate
change. -/
theorem sharpnessP1_upperHalfRelaxedLimit_comp_eq
    (T : Plane ≃L[ℝ] Plane) {u u' : ℕ → Plane → ℝ}
    (h : ∀ n y, u n y = u' n (T y)) (x : Plane) :
    upperHalfRelaxedLimit u' (T x) = upperHalfRelaxedLimit u x := by
  apply le_antisymm
  · have := sharpnessP1_upperHalfRelaxedLimit_comp_le (T.symm : Plane →L[ℝ] Plane) u (T x)
    have he : ∀ n y, u n (T.symm y) = u' n y := fun n y => by rw [h, T.apply_symm_apply]
    simp only [ContinuousLinearEquiv.coe_coe, he, T.symm_apply_apply] at this
    exact this
  · have := sharpnessP1_upperHalfRelaxedLimit_comp_le (T : Plane →L[ℝ] Plane) u' x
    simp only [ContinuousLinearEquiv.coe_coe, ← h] at this
    exact this

end ParetoPeeling
