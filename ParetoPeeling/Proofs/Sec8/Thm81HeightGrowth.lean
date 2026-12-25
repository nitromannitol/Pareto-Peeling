import ParetoPeeling.Proofs.Sec8.Thm81ScaledGrowth
import ParetoPeeling.Proofs.Sec8.Thm81ShellInduction

/-! The occupied-shell estimate gives a lower bound on the rescaled peeling height. -/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ParetoPeeling.Thm81

/-- The selected prism shells whose eight cells all contain a sample point. -/
noncomputable def goodPrismShells {Ω : Type*} (δ : ℝ) (Y : ℕ → Ω → Set Space3)
    (n : ℕ) (ω : Ω) : Finset ℕ := by
  classical
  exact (Finset.range (prismShellCount δ n)).filter fun ℓ =>
    ∀ c : Fin 8, (Y n ω ∩ prismCell δ (prismScale δ n) (1 / 8) ℓ c).Nonempty

/-- A Poisson family has cube-root lower growth at the center infinitely often. -/
theorem poisson3_ae_frequently_rescaled_height_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (Y : ℕ → Ω → Set Space3)
    (hY : ∀ n, HigherDim.IsPoissonPointProcess P (Y n)
      (HigherDim.poissonIntensity (thinDomain δ) n)) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop,
      (1 / 256 : ℝ) * δ ^ (1 / (3 : ℝ)) ≤
        HigherDim.rescaledHeight HigherDim.linfNorm n (Y n ω) 0 := by
  classical
  have hgood : ∀ n ω ℓ, ℓ < prismShellCount δ n →
      (∀ c, (Y n ω ∩ prismCell δ (prismScale δ n) (1 / 8) ℓ c).Nonempty) →
      ℓ ∈ goodPrismShells δ Y n ω := by
    intro n ω ℓ hℓ hcells
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ, hcells⟩
  have hfinite : ∀ᵐ ω ∂P, ∀ n, (Y n ω).Finite := by
    rw [ae_all_iff]
    intro n
    haveI : IsFiniteMeasure (HigherDim.poissonIntensity (thinDomain δ) n) := ⟨by
      rw [HigherDim.poissonIntensity, withDensity_const, Measure.smul_apply,
        smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (thinDomain_isBounded hδ1).measure_lt_top⟩
    exact poisson3_ae_finite (hY n)
  filter_upwards [hfinite,
    poisson3_ae_frequently_scaled_prism_card_lower hδ Y hY (goodPrismShells δ Y) hgood] with ω hf hg
  apply (hg.and_eventually (eventually_ge_atTop 1)).mono
  intro n hn
  have hnpos : 0 < n := by omega
  have hr : 0 < (n : ℝ) ^ (1 / (3 : ℝ)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _
  have hscale : 0 < prismScale δ n := inv_pos.mpr (prismScaleParameter_pos hδ hnpos)
  have hshell : ((goodPrismShells δ Y n ω).card : ℝ) ≤
      HigherDim.heightReal HigherDim.linfNorm (Y n ω) 0 := by
    apply card_le_linf_heightReal_of_occupied_prism_shells hδ hδ1.le hscale (hf n)
    intro ℓ hℓ
    exact (Finset.mem_filter.mp hℓ).2
  have hlower := le_trans hn.1 hshell
  have hmul := mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr hr.le)
  have hcancel : ((n : ℝ) ^ (1 / (3 : ℝ)))⁻¹ *
      ((n : ℝ) ^ (1 / (3 : ℝ)) * δ ^ (1 / (3 : ℝ)) / 256) =
      (1 / 256 : ℝ) * δ ^ (1 / (3 : ℝ)) := by
    field_simp
  rw [hcancel] at hmul
  simpa [HigherDim.rescaledHeight, Real.rpow_neg] using hmul

end ParetoPeeling.Thm81
