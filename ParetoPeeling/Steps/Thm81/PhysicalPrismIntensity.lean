import ParetoPeeling.Steps.Thm81.PhysicalPrismCells
import ParetoPeeling.Steps.Thm81.IsotropicShellIntensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Volumes and restricted Poisson intensities of physical prism cells. -/

open Set MeasureTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The volume of a physical prism cell is the normalized box volume times
the absolute determinant of the prism map. -/
theorem volume_physicalPrismCell_toReal {d : ℕ} (i j : Fin d)
    (δ h ε : ℝ) (hε : 0 ≤ ε) (ℓ : ℕ) (t : Bool) (a : Fin d) (s : Bool) :
    (volume (physicalPrismCell i j δ h ε ℓ t a s)).toReal =
      |LinearMap.det (prismLinear i j δ)| * (2 * ε) ^ d := by
  rw [physicalPrismCell, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), volume_prismShellCell i j h ε hε]

/-- Restricted constant Poisson intensity is finite on a physical prism cell. -/
theorem poissonIntensity_physicalPrismCell_lt_top {d : ℕ} (i j : Fin d)
    (hji : j ≠ i) (δ h ε : ℝ) (hδ : δ ≠ 0) (U : Set (Space d)) (n ℓ : ℕ)
    (t : Bool) (a : Fin d) (s : Bool) :
    poissonIntensity U n (physicalPrismCell i j δ h ε ℓ t a s) < ∞ := by
  rw [poissonIntensity, MeasureTheory.withDensity_const, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_physicalPrismCell i j hji δ h ε hδ ℓ t a s), smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono inter_subset_left).trans_lt (volume_physicalPrismCell_lt_top i j δ h ε ℓ t a s))

/-- Cells contained in the domain have their full homogeneous intensity. -/
theorem poissonIntensity_physicalPrismCell_toReal {d : ℕ} (i j : Fin d)
    (hji : j ≠ i) (δ h ε : ℝ) (hδ : δ ≠ 0) (hε : 0 ≤ ε)
    (U : Set (Space d)) (n ℓ : ℕ) (t : Bool) (a : Fin d) (s : Bool)
    (hsub : physicalPrismCell i j δ h ε ℓ t a s ⊆ U) :
    (poissonIntensity U n (physicalPrismCell i j δ h ε ℓ t a s)).toReal =
      (n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * ε) ^ d) := by
  rw [poissonIntensity, MeasureTheory.withDensity_const, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_physicalPrismCell i j hji δ h ε hδ ℓ t a s),
    Set.inter_eq_left.mpr hsub, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _), volume_physicalPrismCell_toReal i j δ h ε hε]

end ParetoPeeling.HigherDim
