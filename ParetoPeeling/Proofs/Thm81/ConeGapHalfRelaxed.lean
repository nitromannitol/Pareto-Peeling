import ParetoPeeling.Steps.Thm81.UpperHalfRelaxed

/-! # Theorem 8.1, cone-gap sub-step (b): upper half-relaxed limits along moving points

Two deterministic facts about the upper half-relaxed limit `ū` of a sequence `u n` (the definition is
`upperHalfRelaxedLimit` in `Steps/Thm81/UpperHalfRelaxed.lean`):

* `coneGap_coe_le_upperHalfRelaxed_of_tendsto`: values `c k ≤ u (m k) (y k)` along indices `m k → ∞`
  with points `y k → y₀` force `c₀ ≤ ū y₀` for the limit `c₀` of `c`;
* `coneGap_exists_recovering`: if `ū y₀ = h` is real, there are indices `m k → ∞` and points
  `y k → y₀` with values eventually above `h - θ` for every `θ > 0`. -/

open Filter Set Topology

namespace ParetoPeeling.HigherDim

variable {d : ℕ} {u : ℕ → Space d → ℝ}

/-- Values along moving points bound the upper half-relaxed limit from below. -/
theorem coneGap_coe_le_upperHalfRelaxed_of_tendsto {m : ℕ → ℕ} {y : ℕ → Space d}
    {y₀ : Space d} {c : ℕ → ℝ} {c₀ : ℝ}
    (hm : Tendsto m atTop atTop) (hy : Tendsto y atTop (𝓝 y₀))
    (hc : Tendsto c atTop (𝓝 c₀)) (hle : ∀ᶠ k in atTop, c k ≤ u (m k) (y k)) :
    (c₀ : EReal) ≤ upperHalfRelaxedLimit u y₀ := by
  refine le_iInf₂ fun δ hδ => ?_
  have hy' : ∀ᶠ k in atTop, ‖y k - y₀‖ < δ / 2 := by
    have h := tendsto_iff_norm_sub_tendsto_zero.1 hy
    exact h.eventually (gt_mem_nhds (half_pos hδ))
  have hm' : ∀ᶠ k in atTop, 1 ≤ m k ∧ (m k : ℝ)⁻¹ < δ / 2 := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 / δ < N := exists_nat_gt (2 / δ)
    filter_upwards [hm.eventually_ge_atTop N] with k hk
    have hN' : (2 / δ : ℝ) < m k := lt_of_lt_of_le hN (by exact_mod_cast hk)
    have hpos : (0 : ℝ) < m k := lt_trans (by positivity) hN'
    refine ⟨Nat.succ_le_of_lt (Nat.cast_pos.1 hpos), ?_⟩
    rw [inv_lt_comm₀ hpos (half_pos hδ), inv_div]
    exact hN'
  have hk : ∀ᶠ k in atTop, (c k : EReal) ≤ relaxedSup u δ y₀ := by
    filter_upwards [hy', hm', hle] with k h1 h2 h3
    refine (EReal.coe_le_coe_iff.2 h3).trans ?_
    exact coe_le_relaxedSup h2.1 (by linarith [h2.2, h1])
  exact le_of_tendsto (EReal.tendsto_coe.2 hc) hk

/-- If the upper half-relaxed limit at `y₀` is the real number `h`, there are moving points that
approach `y₀` along indices tending to infinity, with values eventually above `h - θ` for every
`θ > 0`. -/
theorem coneGap_exists_recovering {y₀ : Space d} {h : ℝ}
    (hup : upperHalfRelaxedLimit u y₀ = (h : EReal)) :
    ∃ (m : ℕ → ℕ) (y : ℕ → Space d), Tendsto m atTop atTop ∧ Tendsto y atTop (𝓝 y₀) ∧
      ∀ θ : ℝ, 0 < θ → ∀ᶠ k in atTop, h - θ ≤ u (m k) (y k) := by
  have hpair : ∀ k : ℕ, ∃ n : ℕ, ∃ z : Space d, 1 ≤ n ∧
      ‖z - y₀‖ + (n : ℝ)⁻¹ ≤ 1 / ((k : ℝ) + 1) ∧ h - 1 / ((k : ℝ) + 1) < u n z := by
    intro k
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : (h : EReal) ≤ relaxedSup u (1 / ((k : ℝ) + 1)) y₀ := by
      rw [← hup]
      exact upperHalfRelaxedLimit_le_relaxedSup hδ
    have h2 : ((h - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < relaxedSup u (1 / ((k : ℝ) + 1)) y₀ :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) h1
    unfold relaxedSup at h2
    simp only [lt_iSup_iff, exists_prop] at h2
    obtain ⟨n, hn, z, hz, hlt⟩ := h2
    exact ⟨n, z, hn, hz, EReal.coe_lt_coe_iff.1 hlt⟩
  choose m y hm hy hu using hpair
  have hmk : ∀ k : ℕ, (k : ℝ) + 1 ≤ m k := by
    intro k
    have hnorm := norm_nonneg (y k - y₀)
    have hm1 : (1 : ℝ) ≤ m k := by exact_mod_cast hm k
    have hmpos : (0 : ℝ) < m k := by linarith
    have hinv : (m k : ℝ)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
      rw [inv_eq_one_div ((k : ℝ) + 1)]
      linarith [hy k]
    exact (inv_le_inv₀ hmpos (by positivity)).1 hinv
  have hmnat : ∀ k : ℕ, k + 1 ≤ m k := fun k => by
    have := hmk k
    exact_mod_cast this
  refine ⟨m, y, tendsto_atTop_mono hmnat (tendsto_add_atTop_nat 1), ?_, ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat)
    intro k
    have := hy k
    have hinv : (0 : ℝ) ≤ (m k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  · intro θ hθ
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hθ)]
      with k hk
    linarith [hu k]

end ParetoPeeling.HigherDim
