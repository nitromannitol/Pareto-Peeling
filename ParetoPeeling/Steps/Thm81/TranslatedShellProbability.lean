import ParetoPeeling.Steps.Thm81.PoissonRecenter
import ParetoPeeling.Steps.Thm81.PeelTranslation
import ParetoPeeling.Steps.Thm81.ExponentialBorelCantelli

/-! Isotropic shell concentration at arbitrary centers. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The isotropic shell lower-tail estimate holds around any center. -/
theorem poisson_restricted_translated_shell_height_le_tail {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (Space d)} {U : Set (Space d)} {n : ℕ}
    (hY : IsPoissonPointProcess P Y (poissonIntensity U n)) (a : Space d) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h) (m : ℕ)
    (hsub : ∀ ℓ < m, ∀ j s, ∀ z ∈ isotropicShellCell h ε ℓ j s, a + z ∈ U)
    (hmean : Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (n : ℝ) * (2 * ε) ^ d) :
    P {ω | (Y ω).Finite ∧ ∃ x : Space d, (∀ j, |(x - a) j| ≤ ε) ∧
        heightReal linfNorm (Y ω) x < (m : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * ((d * 2 : ℕ) : ℝ))))) := by
  have hp := poisson_restricted_isotropicShell_height_le_tail i (poisson_recenter_restricted hY a)
    hh hε hgap m hsub hmean
  apply (measure_mono ?_).trans hp
  intro ω hω
  obtain ⟨hfin, x, hx, hhx⟩ := hω
  refine ⟨hfin.image _, x - a, hx, ?_⟩
  rwa [heightReal_linf_translate]

/-- For an arbitrary fixed center, the translated shell-growth estimate
holds eventually almost surely along any sequence satisfying its hypotheses. -/
theorem poisson_ae_eventually_translated_shell_height_lower {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (N : ℕ → ℕ)
    (a : Space d) (h ε : ℕ → ℝ)
    (hY : ∀ k, IsPoissonPointProcess P (Y k) (poissonIntensity U (N k)))
    (hh : ∀ k, 0 < h k) (hε : ∀ k, 0 ≤ ε k) (hgap : ∀ k, 4 * ε k < h k)
    (hsub : ∀ k ℓ, ℓ < k → ∀ j s z, z ∈ isotropicShellCell (h k) (ε k) ℓ j s → a + z ∈ U)
    (hmean : ∀ k, Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤
      (N k : ℝ) * (2 * ε k) ^ d) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (Y k ω).Finite →
      ∀ x : Space d, (∀ j, |(x - a) j| ≤ ε k) →
        (k : ℝ) / 4 ≤ heightReal linfNorm (Y k ω) x := by
  have hp := poisson_ae_eventually_isotropicShell_height_lower i
    (fun k ω => (fun z : Space d => z - a) '' Y k ω)
    ((fun z : Space d => a + z) ⁻¹' U) N h ε
    (fun k => poisson_recenter_restricted (hY k) a) hh hε hgap hsub hmean
  filter_upwards [hp] with ω hω
  filter_upwards [hω] with k hk hf x hx
  have hx' := hk (hf.image _) (x - a) hx
  rwa [heightReal_linf_translate] at hx'

end ParetoPeeling.HigherDim
