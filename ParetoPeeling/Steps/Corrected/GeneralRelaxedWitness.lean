import ParetoPeeling.Statements.Thm11General
import ParetoPeeling.Infra.HalfRelaxed

/-! # Stability of the finite-witness property under lower half-relaxed limits -/

open Set Filter

namespace ParetoPeeling

/-- A finite real lower half-relaxed limit inherits the global finite-witness
property from any sequence that has that property eventually. -/
theorem lowerHalfRelaxedLimit_hasFiniteWitnessProperty
    (φ : PlanarNorm) (u : ℕ → Plane → ℝ) (v : Plane → ℝ)
    (hv : ∀ x, (v x : EReal) = lowerHalfRelaxedLimit u x)
    (hu : ∀ᶠ n in atTop, HasFiniteWitnessProperty φ (u n)) :
    HasFiniteWitnessProperty φ v := by
  intro F hF x hx
  obtain ⟨z, hz, hmin⟩ := F.exists_min_image v hF
  refine ⟨z, hz, ?_⟩
  by_contra h
  have hxz : v x < v z := lt_of_not_ge h
  let c : ℝ := (v x + v z) / 2
  have hcx : v x < c := by dsimp [c]; linarith
  have hcz : c < v z := by dsimp [c]; linarith
  have hFbound : ∀ᶠ n in atTop, ∀ y ∈ (F : Set Plane), c < u n y :=
    eventually_forall_lt_of_lt_lowerHalfRelaxedLimit F.finite_toSet.isCompact (by
      intro y hy
      rw [← hv y]
      exact EReal.coe_lt_coe_iff.mpr (hcz.trans_le (hmin y hy)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu.and hFbound)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  let δ : ℝ := min r (((N : ℝ) + 1)⁻¹)
  have hδ : 0 < δ := lt_min hr (by positivity)
  have hbound : (c : EReal) ≤ relaxedInf u δ x := by
    refine le_iInf₂ fun n hn => le_iInf₂ fun y hy => ?_
    have hinv : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
      have := min_le_right r (((N : ℝ) + 1)⁻¹)
      have := norm_nonneg (y - x)
      dsimp [δ] at hy
      linarith
    have hnN : N ≤ n := by have := succ_le_of_inv_le hn hinv; omega
    have hyhull : y ∈ interior (paretoHull φ (F : Set Plane)) := by
      apply hrsub
      rw [Metric.mem_ball, dist_eq_norm]
      have := min_le_left r (((N : ℝ) + 1)⁻¹)
      have hinvpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hn)
      dsimp [δ] at hy
      linarith
    obtain ⟨w, hw, hwle⟩ := (hN n hnN).1 F hF y hyhull
    exact EReal.coe_le_coe_iff.mpr (le_trans (le_of_lt ((hN n hnN).2 w hw)) hwle)
  have hlim : (c : EReal) ≤ lowerHalfRelaxedLimit u x :=
    hbound.trans (relaxedInf_le_lowerHalfRelaxedLimit hδ)
  rw [← hv x] at hlim
  exact (not_le_of_gt hcx) (EReal.coe_le_coe_iff.mp hlim)

end ParetoPeeling
