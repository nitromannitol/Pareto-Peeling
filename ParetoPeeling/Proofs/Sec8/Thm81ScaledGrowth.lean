import ParetoPeeling.Proofs.Sec8.Thm81Scale
import ParetoPeeling.Proofs.Sec8.Thm81GrowthReduction

/-! Almost-sure recurrence of numerous occupied prism shells at the cube-root scale. -/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ParetoPeeling.Thm81

/-- Almost surely, at least one quarter of the selected shells are good
infinitely often. No independence across intensities is required. -/
theorem poisson3_ae_frequently_many_scaled_prism_levels
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) (Y : ℕ → Ω → Set Space3)
    (hY : ∀ n, HigherDim.IsPoissonPointProcess P (Y n) (HigherDim.poissonIntensity (thinDomain δ) n))
    (G : ℕ → Ω → Finset ℕ)
    (hG : ∀ n ω ℓ, ℓ < prismShellCount δ n →
      (∀ c, (Y n ω ∩ prismCell δ (prismScale δ n) (1 / 8) ℓ c).Nonempty) → ℓ ∈ G n ω) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, (prismShellCount δ n : ℝ) ≤ 4 * (G n ω).card := by
  apply ae_frequently_of_tendsto_measure_compl_zero P
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_shell_tail_zero (tendsto_prismShellCount_atTop hδ))
  · exact Filter.Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [eventually_ge_atTop 1,
      (tendsto_prismScaleParameter_atTop hδ).eventually (eventually_ge_atTop 1)] with n hn ht
    exact poisson3_measure_few_scaled_prism_levels_le hδ (by omega) (hY n) ht (G n) (hG n)


/-- The number of good shells reaches a fixed multiple of the cube-root
intensity and domain width infinitely often almost surely. -/
theorem poisson3_ae_frequently_scaled_prism_card_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) (Y : ℕ → Ω → Set Space3)
    (hY : ∀ n, HigherDim.IsPoissonPointProcess P (Y n) (HigherDim.poissonIntensity (thinDomain δ) n))
    (G : ℕ → Ω → Finset ℕ)
    (hG : ∀ n ω ℓ, ℓ < prismShellCount δ n →
      (∀ c, (Y n ω ∩ prismCell δ (prismScale δ n) (1 / 8) ℓ c).Nonempty) → ℓ ∈ G n ω) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / (3 : ℝ)) * δ ^ (1 / (3 : ℝ)) / 256 ≤ (G n ω).card := by
  filter_upwards [poisson3_ae_frequently_many_scaled_prism_levels hδ Y hY G hG] with ω hω
  have ht : ∀ᶠ n in atTop, 8 ≤ prismScaleParameter δ n :=
    (tendsto_prismScaleParameter_atTop hδ).eventually (eventually_ge_atTop 8)
  apply (hω.and_eventually ht).mono
  intro n hn
  have hlower := prismShellCount_lower_factor hδ.le n hn.2
  linarith [hn.1]

end ParetoPeeling.Thm81
