import ParetoPeeling.Infra.HalfRelaxed

/-! # Half-relaxed limits of locally sandwiched sequences -/

open Set Filter Metric
open scoped Topology

namespace ParetoPeeling

/-- A locally uniform comparison with a uniformly convergent sequence bounds
both half-relaxed limits by the limiting profile and the prescribed error. -/
theorem sharpnessP1_halfRelaxed_sandwich {u v : ℕ → Plane → ℝ} {g : Plane → ℝ}
    {V : Set Plane} {x : Plane} {E : ℝ}
    (hV : V ∈ 𝓝 x) (hv : TendstoUniformlyOn v g atTop V) (hg : ContinuousAt g x)
    (hcmp : ∀ᶠ n : ℕ in atTop, ∀ y ∈ V, v n y ≤ u n y ∧ u n y ≤ v n y + E) :
    (g x : EReal) ≤ lowerHalfRelaxedLimit u x ∧
      upperHalfRelaxedLimit u x ≤ ((g x + E : ℝ) : EReal) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hcmp
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hlocal : ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, 1 ≤ n → ∀ y : Plane,
      ‖y - x‖ + (n : ℝ)⁻¹ ≤ δ →
        g x - ε ≤ u n y ∧ u n y ≤ g x + E + ε := by
    intro ε hε
    obtain ⟨d, hd, hnear⟩ := exists_forall_abs_sub_lt_of_tendstoUniformlyOn hV hv hg hε
    let δ := min d (min (r / 2) ((N : ℝ) + 1)⁻¹)
    refine ⟨δ, ?_, ?_⟩
    · exact lt_min hd (lt_min (half_pos hr) (by positivity))
    · intro n hn y hy
      have hnd : (n : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
        have h := min_le_right d (min (r / 2) ((N : ℝ) + 1)⁻¹)
        have h' := min_le_right (r / 2) ((N : ℝ) + 1)⁻¹
        have := norm_nonneg (y - x)
        dsimp only [δ] at hy
        linarith
      have hnN : N ≤ n := le_trans (Nat.le_succ N) (succ_le_of_inv_le hn hnd)
      have hyV : y ∈ V := hrV (by
        rw [mem_ball, dist_eq_norm]
        have h := min_le_right d (min (r / 2) ((N : ℝ) + 1)⁻¹)
        have h' := min_le_left (r / 2) ((N : ℝ) + 1)⁻¹
        have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
        dsimp only [δ] at hy
        linarith)
      have hvnear := abs_sub_lt_iff.mp (hnear n hn y (le_trans hy (min_le_left _ _)))
      have hu := hN n hnN y hyV
      constructor <;> linarith
  constructor
  · rw [← EReal.ge_of_forall_gt_iff_ge]
    intro z hz
    rw [EReal.coe_lt_coe_iff] at hz
    obtain ⟨δ, hδ, hloc⟩ := hlocal (g x - z) (sub_pos.2 hz)
    refine (show (z : EReal) ≤ relaxedInf u δ x from le_iInf₂ fun n hn => le_iInf₂ fun y hy => ?_).trans
      (relaxedInf_le_lowerHalfRelaxedLimit hδ)
    exact EReal.coe_le_coe_iff.2 (by linarith [(hloc n hn y hy).1])
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro z hz
    rw [EReal.coe_lt_coe_iff] at hz
    obtain ⟨δ, hδ, hloc⟩ := hlocal (z - (g x + E)) (sub_pos.2 hz)
    refine (upperHalfRelaxedLimit_le_relaxedSup hδ).trans (iSup₂_le fun n hn => iSup₂_le fun y hy => ?_)
    exact EReal.coe_le_coe_iff.2 (by linarith [(hloc n hn y hy).2])

end ParetoPeeling
