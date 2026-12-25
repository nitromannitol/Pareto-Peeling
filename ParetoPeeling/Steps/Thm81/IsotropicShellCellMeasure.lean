import ParetoPeeling.Steps.Thm81.IsotropicShellGeometry
import ParetoPeeling.Steps.Thm81.DiagonalOrderedBoxes
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Measurability and volume of isotropic shell cells. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace ParetoPeeling.HigherDim

/-- A shell cell is a closed coordinate box. -/
theorem isClosed_isotropicShellCell {d : ℕ} (h ε : ℝ) (n : ℕ) (i : Fin d) (s : Bool) :
    IsClosed (isotropicShellCell h ε n i s) := by
  have heq : isotropicShellCell h ε n i s =
      ⋂ j : Fin d, {x : Space d | |x j - (((n : ℝ) + 1) * h) *
        (if j = i then boolSgn s else 0)| ≤ ε} := by
    ext x
    simp [isotropicShellCell]
  rw [heq]
  apply isClosed_iInter
  intro j
  exact isClosed_le (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).sub continuous_const).abs)
    continuous_const

theorem measurableSet_isotropicShellCell {d : ℕ} (h ε : ℝ) (n : ℕ) (i : Fin d) (s : Bool) :
    MeasurableSet (isotropicShellCell h ε n i s) :=
  (isClosed_isotropicShellCell h ε n i s).measurableSet

/-- Every isotropic shell cell has volume `(2 * ε)^d`. -/
theorem volume_isotropicShellCell {d : ℕ} (h ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) (i : Fin d) (s : Bool) :
    (volume (isotropicShellCell h ε n i s)).toReal = (2 * ε) ^ d := by
  let c : Fin d → ℝ := fun j => (((n : ℝ) + 1) * h) * (if j = i then boolSgn s else 0)
  have hset : isotropicShellCell h ε n i s =
      (WithLp.ofLp : Space d → (Fin d → ℝ)) ⁻¹' Set.Icc (fun j => c j - ε) (fun j => c j + ε) := by
    ext x
    simp only [isotropicShellCell, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    constructor
    · intro hx
      constructor <;> intro j <;> have hj := abs_le.mp (hx j) <;> dsimp [c] at * <;> linarith
    · rintro ⟨hl, hu⟩ j
      apply abs_le.mpr
      constructor <;> dsimp [c] at * <;> linarith [hl j, hu j]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet]
  rw [Real.volume_Icc_pi_toReal (by intro j; linarith)]
  simp_rw [show ∀ j, (c j + ε) - (c j - ε) = 2 * ε from fun j => by ring]
  simp

/-- Every isotropic shell cell has finite volume. -/
theorem volume_isotropicShellCell_lt_top {d : ℕ} (h ε : ℝ)
    (n : ℕ) (i : Fin d) (s : Bool) :
    volume (isotropicShellCell h ε n i s) < ∞ := by
  let c : Fin d → ℝ := fun j => (((n : ℝ) + 1) * h) * (if j = i then boolSgn s else 0)
  have hset : isotropicShellCell h ε n i s =
      (WithLp.ofLp : Space d → (Fin d → ℝ)) ⁻¹' Set.Icc (fun j => c j - ε) (fun j => c j + ε) := by
    ext x
    simp only [isotropicShellCell, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    constructor
    · intro hx
      constructor <;> intro j <;> have hj := abs_le.mp (hx j) <;> dsimp [c] at * <;> linarith
    · rintro ⟨hl, hu⟩ j
      apply abs_le.mpr
      constructor <;> dsimp [c] at * <;> linarith [hl j, hu j]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet]
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

end ParetoPeeling.HigherDim
