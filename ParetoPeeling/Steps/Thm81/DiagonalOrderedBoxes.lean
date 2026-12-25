import ParetoPeeling.Steps.Thm81.ExpectedOccupiedCells
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Ordered boxes in generator coordinates for cone-chain lower bounds. -/

open Set MeasureTheory
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- A box occupying the first third of a diagonal subdivision cell. -/
def diagonalOrderBox {d n : ℕ} (u : Fin d → ℝ) (i : Fin n) : Set (Fin d → ℝ) :=
  Set.Icc (fun j => (i.val : ℝ) * u j) (fun j => ((i.val : ℝ) + 1 / 3) * u j)

/-- Diagonal boxes are measurable. -/
theorem measurableSet_diagonalOrderBox {d n : ℕ} (u : Fin d → ℝ) (i : Fin n) :
    MeasurableSet (diagonalOrderBox u i) := by
  exact isClosed_Icc.measurableSet

/-- Every diagonal box lies in the coordinate interval from zero to `n • u`. -/
theorem diagonalOrderBox_subset {d n : ℕ} (u : Fin d → ℝ) (hu : ∀ j, 0 ≤ u j)
    (i : Fin n) : diagonalOrderBox u i ⊆ Set.Icc 0 (fun j => (n : ℝ) * u j) := by
  intro x hx
  constructor
  · intro j
    have h := hx.1 j
    have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    exact (mul_nonneg hn (hu j)).trans h
  · intro j
    have h := hx.2 j
    have hin : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hm : ((i.val : ℝ) + 1 / 3) * u j ≤ (n : ℝ) * u j := by
      nlinarith [hu j]
    exact h.trans hm

/-- Earlier boxes precede later boxes in every generator coordinate. -/
theorem diagonalOrderBox_order {d n : ℕ} (u : Fin d → ℝ) (hu : ∀ j, 0 ≤ u j)
    (i j : Fin n) (hij : i < j) (x y : Fin d → ℝ)
    (hx : x ∈ diagonalOrderBox u i) (hy : y ∈ diagonalOrderBox u j) :
    x ≤ y := by
  intro a
  have hix := hx.2 a
  have hjy := hy.1 a
  have hn : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  nlinarith [hu a]

/-- Different diagonal boxes are disjoint when one coordinate width is positive. -/
theorem diagonalOrderBox_disjoint {d n : ℕ} (u : Fin d → ℝ) (k : Fin d)
    (hk : 0 < u k) : Pairwise (Function.onFun Disjoint (diagonalOrderBox (n := n) u)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi := hxi.2 k
    have hj := hxj.1 k
    have hn : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    nlinarith
  · have hj := hxj.2 k
    have hi := hxi.1 k
    have hn : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
    nlinarith

/-- Every diagonal box has volume equal to the product of one-third widths. -/
theorem volume_diagonalOrderBox {d n : ℕ} (u : Fin d → ℝ) (hu : ∀ j, 0 ≤ u j)
    (i : Fin n) : (volume (diagonalOrderBox u i)).toReal = ∏ j, (u j / 3) := by
  rw [diagonalOrderBox, Real.volume_Icc_pi_toReal]
  · apply Finset.prod_congr rfl
    intro j _
    ring
  · intro j
    nlinarith [hu j]

end ParetoPeeling.HigherDim
