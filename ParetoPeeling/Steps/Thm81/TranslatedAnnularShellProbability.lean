import ParetoPeeling.Steps.Thm81.AnnularShellProbability
import ParetoPeeling.Steps.Thm81.TranslatedShellProbability

/-! Almost-sure shell growth on boxes around arbitrary centers. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Annular shells give an exponential lower-tail bound for the height
throughout a translated query box. -/
theorem poisson_restricted_translated_annular_height_le_tail {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (Space d)} {U : Set (Space d)} {n : ℕ}
    (hY : IsPoissonPointProcess P Y (poissonIntensity U n)) (a : Space d) {h ε q : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h) (hεq : ε ≤ q)
    (r m : ℕ) (hbox : 4 * q < ((r : ℝ) + 1) * h)
    (hsub : ∀ ℓ < m, ∀ j s z, z ∈ isotropicShellCell h ε (r + ℓ) j s → a + z ∈ U)
    (hmean : Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (n : ℝ) * (2 * ε) ^ d) :
    P {ω | (Y ω).Finite ∧ ∃ x : Space d, (∀ j, |(x - a) j| ≤ q) ∧
        heightReal linfNorm (Y ω) x < (m : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * ((d * 2 : ℕ) : ℝ))))) := by
  have hp := poisson_annular_isotropicShell_height_le_tail i (poisson_recenter_restricted hY a)
    hh hε hgap hεq r m hbox
    (poissonIntensity_isotropicShellCell_lt_top ((fun z => a + z) ⁻¹' U) n h ε)
    (fun ℓ hℓ j s => by
      have hs : isotropicShellCell h ε (r + ℓ) j s ⊆ ((fun z : Space d => a + z) ⁻¹' U) :=
        hsub ℓ hℓ j s
      rw [poissonIntensity_isotropicShellCell_toReal ((fun z : Space d => a + z) ⁻¹' U) n h ε hε _ _ _ hs]
      exact hmean)
  apply (measure_mono ?_).trans hp
  intro ω hω
  obtain ⟨hfin, x, hx, hhx⟩ := hω
  refine ⟨hfin.image _, x - a, hx, ?_⟩
  rwa [heightReal_linf_translate]

/-- Annular shell bounds hold eventually almost surely on a fixed query box. -/
theorem poisson_ae_eventually_translated_annular_height_lower {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (N r : ℕ → ℕ)
    (a : Space d) (q : ℝ) (h ε : ℕ → ℝ)
    (hY : ∀ k, IsPoissonPointProcess P (Y k) (poissonIntensity U (N k)))
    (hh : ∀ k, 0 < h k) (hε : ∀ k, 0 ≤ ε k) (hgap : ∀ k, 4 * ε k < h k)
    (hεq : ∀ k, ε k ≤ q) (hbox : ∀ k, 4 * q < ((r k : ℝ) + 1) * h k)
    (hsub : ∀ k ℓ, ℓ < k → ∀ j s z,
      z ∈ isotropicShellCell (h k) (ε k) (r k + ℓ) j s → a + z ∈ U)
    (hmean : ∀ k, Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤
      (N k : ℝ) * (2 * ε k) ^ d) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (Y k ω).Finite →
      ∀ x : Space d, (∀ j, |(x - a) j| ≤ q) →
        (k : ℝ) / 4 ≤ heightReal linfNorm (Y k ω) x := by
  have hd : (0 : ℝ) < 8 * ((d * 2 : ℕ) : ℝ) := by
    have : 0 < d := Nat.zero_lt_of_lt i.isLt
    positivity
  let A : ℕ → Set Ω := fun k => {ω | (Y k ω).Finite ∧ ∃ x : Space d,
    (∀ j, |(x - a) j| ≤ q) ∧ heightReal linfNorm (Y k ω) x < (k : ℝ) / 4}
  have htail : ∀ k, P (A k) ≤ ENNReal.ofReal (Real.exp (-(1 / (8 * ((d * 2 : ℕ) : ℝ))) * k)) := by
    intro k
    convert poisson_restricted_translated_annular_height_le_tail i (hY k) a (hh k) (hε k)
      (hgap k) (hεq k) (r k) k (hbox k) (hsub k) (hmean k) using 1
    congr 2
    ring
  filter_upwards [ae_eventually_notMem_of_exponential_bound P A (one_div_pos.mpr hd) htail] with ω hω
  filter_upwards [hω] with k hk hf x hx
  by_contra hnot
  exact hk ⟨hf, x, hx, lt_of_not_ge hnot⟩

end ParetoPeeling.HigherDim
