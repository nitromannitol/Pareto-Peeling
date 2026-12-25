import ParetoPeeling.Steps.Thm81.UpperHalfRelaxed

/-! Recovering sequences for higher-dimensional half-relaxed limits. -/

open Filter Set Topology Metric

namespace ParetoPeeling.HigherDim

/-- A finite lower half-relaxed limit is realized along a sequence of
indices tending to infinity and queries approaching the contact point. -/
theorem lowerHalfRelaxedLimit_exists_recovery {d : ℕ} {u : ℕ → Space d → ℝ}
    {x : Space d} {m : ℝ} (hm : lowerHalfRelaxedLimit u x = (m : EReal)) :
    ∃ k : ℕ → ℕ, ∃ y : ℕ → Space d, Tendsto k atTop atTop ∧
      Tendsto y atTop (𝓝 x) ∧ Tendsto (fun j => u (k j) (y j)) atTop (𝓝 m) := by
  have hex : ∀ j : ℕ, ∃ n : ℕ, ∃ y : Space d,
      1 ≤ n ∧ ‖y - x‖ + (n : ℝ)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ ∧
        u n y < m + ((j : ℝ) + 1)⁻¹ := by
    intro j
    have hj : 0 < ((j : ℝ) + 1)⁻¹ := by positivity
    have hlt : relaxedInf u (((j : ℝ) + 1)⁻¹) x <
        ((m + ((j : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
      apply (relaxedInf_le_lowerHalfRelaxedLimit hj).trans_lt
      rw [hm]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    simp only [relaxedInf, iInf_lt_iff] at hlt
    obtain ⟨n, hn, y, hy, hval⟩ := hlt
    exact ⟨n, y, hn, hy, EReal.coe_lt_coe_iff.1 hval⟩
  choose k y hk hy hval using hex
  have hkt : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans ((Nat.le_succ j).trans (ParetoPeeling.succ_le_of_inv_le (hk j)
      (by have := norm_nonneg (y j - x); linarith [hy j])))
  have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hyt : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hinv.eventually (gt_mem_nhds hε)] with j hj
    rw [dist_eq_norm]
    have := inv_nonneg.mpr (show (0 : ℝ) ≤ (k j : ℝ) by positivity)
    linarith [hy j]
  refine ⟨k, y, hkt, hyt, ?_⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨δ, hδ, hinf⟩ := exists_lt_relaxedInf (u := u) (x := x)
      (c := (a : EReal)) (by rw [hm]; exact EReal.coe_lt_coe_iff.2 ha)
    filter_upwards [hinv.eventually (gt_mem_nhds hδ)] with j hj
    have h := hinf.trans_le (relaxedInf_le_coe (u := u) (hk j) (hy j |>.trans hj.le))
    exact EReal.coe_lt_coe_iff.1 h
  · intro b hb
    filter_upwards [hinv.eventually (gt_mem_nhds (show 0 < b - m by linarith))] with j hj
    linarith [hval j]

/-- A finite upper half-relaxed limit is realized along a recovering
sequence of indices and queries. -/
theorem upperHalfRelaxedLimit_exists_recovery {d : ℕ} {u : ℕ → Space d → ℝ}
    {x : Space d} {m : ℝ} (hm : upperHalfRelaxedLimit u x = (m : EReal)) :
    ∃ k : ℕ → ℕ, ∃ y : ℕ → Space d, Tendsto k atTop atTop ∧
      Tendsto y atTop (𝓝 x) ∧ Tendsto (fun j => u (k j) (y j)) atTop (𝓝 m) := by
  have hex : ∀ j : ℕ, ∃ n : ℕ, ∃ y : Space d,
      1 ≤ n ∧ ‖y - x‖ + (n : ℝ)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ ∧
        m - ((j : ℝ) + 1)⁻¹ < u n y := by
    intro j
    have hj : 0 < ((j : ℝ) + 1)⁻¹ := by positivity
    have hlt : ((m - ((j : ℝ) + 1)⁻¹ : ℝ) : EReal) <
        relaxedSup u (((j : ℝ) + 1)⁻¹) x := by
      apply (show ((m - ((j : ℝ) + 1)⁻¹ : ℝ) : EReal) < (m : EReal) from
        EReal.coe_lt_coe_iff.2 (by linarith)).trans_le
      rw [← hm]
      exact upperHalfRelaxedLimit_le_relaxedSup hj
    simp only [relaxedSup, lt_iSup_iff] at hlt
    obtain ⟨n, hn, y, hy, hval⟩ := hlt
    exact ⟨n, y, hn, hy, EReal.coe_lt_coe_iff.1 hval⟩
  choose k y hk hy hval using hex
  have hkt : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans ((Nat.le_succ j).trans (ParetoPeeling.succ_le_of_inv_le (hk j)
      (by have := norm_nonneg (y j - x); linarith [hy j])))
  have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hyt : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hinv.eventually (gt_mem_nhds hε)] with j hj
    rw [dist_eq_norm]
    have := inv_nonneg.mpr (show (0 : ℝ) ≤ (k j : ℝ) by positivity)
    linarith [hy j]
  refine ⟨k, y, hkt, hyt, ?_⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hinv.eventually (gt_mem_nhds (show 0 < m - a by linarith))] with j hj
    linarith [hval j]
  · intro b hb
    obtain ⟨δ, hδ, hsup⟩ := exists_relaxedSup_lt (u := u) (x := x)
      (c := (b : EReal)) (by rw [hm]; exact EReal.coe_lt_coe_iff.2 hb)
    filter_upwards [hinv.eventually (gt_mem_nhds hδ)] with j hj
    have h := (coe_le_relaxedSup (u := u) (hk j) (hy j |>.trans hj.le)).trans_lt hsup
    exact EReal.coe_lt_coe_iff.1 h

end ParetoPeeling.HigherDim
