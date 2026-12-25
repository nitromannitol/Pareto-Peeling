import ParetoPeeling.Steps.Thm81.IsotropicShellProbability
import ParetoPeeling.Steps.Thm81.FiniteCloudEvent

/-! Restricted Poisson intensity of isotropic shell cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Each shell cell has finite restricted constant intensity. -/
theorem poissonIntensity_isotropicShellCell_lt_top {d : ℕ} (U : Set (Space d))
    (n : ℕ) (h ε : ℝ) (ℓ : ℕ) (j : Fin d) (s : Bool) :
    poissonIntensity U n (isotropicShellCell h ε ℓ j s) < ∞ := by
  rw [poissonIntensity, MeasureTheory.withDensity_const, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_isotropicShellCell h ε ℓ j s), smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono inter_subset_left).trans_lt (volume_isotropicShellCell_lt_top h ε ℓ j s))

/-- A cell contained in the domain has its full homogeneous intensity. -/
theorem poissonIntensity_isotropicShellCell_toReal {d : ℕ} (U : Set (Space d))
    (n : ℕ) (h ε : ℝ) (hε : 0 ≤ ε) (ℓ : ℕ) (j : Fin d) (s : Bool)
    (hsub : isotropicShellCell h ε ℓ j s ⊆ U) :
    (poissonIntensity U n (isotropicShellCell h ε ℓ j s)).toReal =
      (n : ℝ) * (2 * ε) ^ d := by
  rw [poissonIntensity, MeasureTheory.withDensity_const, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_isotropicShellCell h ε ℓ j s),
    Set.inter_eq_left.mpr hsub, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _), volume_isotropicShellCell h ε hε]

/-- Occupied shells force uniform height growth when their cells lie in the domain. -/
theorem poisson_restricted_isotropicShell_height_le_tail {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (Space d)} {U : Set (Space d)} {n : ℕ}
    (hY : IsPoissonPointProcess P Y (poissonIntensity U n)) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h) (m : ℕ)
    (hsub : ∀ ℓ < m, ∀ j s, isotropicShellCell h ε ℓ j s ⊆ U)
    (hmean : Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (n : ℝ) * (2 * ε) ^ d) :
    P {ω | (Y ω).Finite ∧ ∃ x : Space d, (∀ j, |x j| ≤ ε) ∧
        heightReal linfNorm (Y ω) x < (m : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * ((d * 2 : ℕ) : ℝ))))) := by
  apply poisson_isotropicShell_height_le_tail i hY hh hε hgap m
  · exact poissonIntensity_isotropicShellCell_lt_top U n h ε
  · intro ℓ hℓ j s
    rw [poissonIntensity_isotropicShellCell_toReal U n h ε hε ℓ j s (hsub ℓ hℓ j s)]
    exact hmean

end ParetoPeeling.HigherDim
