import ParetoPeeling.Proofs.Sec8.Thm81CellsDomain
import ParetoPeeling.Proofs.Sec8.Thm81CellsVolume

/-! Intensity of a prism cell contained in the thin domain. -/

open MeasureTheory Set
open scoped ENNReal

namespace ParetoPeeling.Thm81

/-- A cell fitting inside the thin domain has intensity equal to `n` times
    its physical volume. -/
theorem poissonIntensity_prismCell {δ h ε : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (n ℓ : ℕ) (c : Fin 8) (hfit : h * (2 * ((ℓ : ℝ) + 1) + ε) < 1) :
    HigherDim.poissonIntensity (thinDomain δ) n (prismCell δ h ε ℓ c) =
      ENNReal.ofReal (n : ℝ) *
        (ENNReal.ofReal (δ * h ^ 3 / 2) * ENNReal.ofReal (2 * ε) ^ 3) := by
  rw [HigherDim.poissonIntensity, withDensity_const, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_prismCell δ h ε ℓ c),
    Set.inter_eq_left.mpr (prismCell_subset_thinDomain hδ hh ℓ c hfit),
    volume_prismCell hδ hh]

/-- Every prism cell fitting in the domain has finite Poisson intensity. -/
theorem poissonIntensity_prismCell_lt_top {δ h ε : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (n ℓ : ℕ) (c : Fin 8) (hfit : h * (2 * ((ℓ : ℝ) + 1) + ε) < 1) :
    HigherDim.poissonIntensity (thinDomain δ) n (prismCell δ h ε ℓ c) < ∞ := by
  rw [poissonIntensity_prismCell hδ hh n ℓ c hfit]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))

/-- The intensity of every prism cell is finite, even outside the domain. -/
theorem poissonIntensity_prismCell_lt_top_all {δ h ε : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (n ℓ : ℕ) (c : Fin 8) :
    HigherDim.poissonIntensity (thinDomain δ) n (prismCell δ h ε ℓ c) < ∞ := by
  have hv : volume (prismCell δ h ε ℓ c) < ∞ := by
    rw [volume_prismCell hδ hh]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  calc
    HigherDim.poissonIntensity (thinDomain δ) n (prismCell δ h ε ℓ c) ≤
        ENNReal.ofReal (n : ℝ) * volume (prismCell δ h ε ℓ c) := by
      rw [HigherDim.poissonIntensity, withDensity_const, Measure.smul_apply, smul_eq_mul]
      gcongr
      exact Measure.restrict_le_self
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv

/-- A numerical lower bound on `n` times the cell volume gives the intensity
    threshold used in the eight-cell concentration estimate. -/
theorem four_le_poissonIntensity_prismCell {δ h ε : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hε : 0 ≤ ε) (n ℓ : ℕ) (c : Fin 8)
    (hfit : h * (2 * ((ℓ : ℝ) + 1) + ε) < 1)
    (hmean : 4 ≤ (n : ℝ) * (δ * h ^ 3 / 2) * (2 * ε) ^ 3) :
    ENNReal.ofReal 4 ≤ HigherDim.poissonIntensity (thinDomain δ) n (prismCell δ h ε ℓ c) := by
  rw [poissonIntensity_prismCell hδ hh n ℓ c hfit]
  have hfactor : 0 ≤ δ * h ^ 3 / 2 := by positivity
  have he : 0 ≤ 2 * ε := by positivity
  calc
    ENNReal.ofReal 4 ≤ ENNReal.ofReal ((n : ℝ) * (δ * h ^ 3 / 2) * (2 * ε) ^ 3) :=
      ENNReal.ofReal_le_ofReal hmean
    _ = ENNReal.ofReal (n : ℝ) *
        (ENNReal.ofReal (δ * h ^ 3 / 2) * ENNReal.ofReal (2 * ε) ^ 3) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) hfactor),
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_pow he]
      ring

end ParetoPeeling.Thm81
