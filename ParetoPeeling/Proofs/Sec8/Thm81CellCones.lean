import ParetoPeeling.Proofs.Sec8.Thm81Cells
import ParetoPeeling.Proofs.Sec8.Thm81Cones

/-! Strict normalized cone witnesses between occupied prism cells. -/

namespace ParetoPeeling.Thm81

/-- The `(1,2,0)` outer cell witnesses the positive first normalized cone
from every vertex cell in an inner shell. -/
theorem normalizedPrismCell_first_cone {r R : ℝ} (hr : 0 ≤ r) (hgap : r + 1 ≤ R)
    {c : Fin 8} {x y : Fin 3 → ℝ}
    (hx : x ∈ normalizedPrismCell (1 / 8) r c)
    (hy : y ∈ normalizedPrismCell (1 / 8) R 0) :
    0 < y 0 - x 0 ∧ 2 * |y 2 - x 2| < y 1 - x 1 := by
  have hx0 := abs_lt.mp (hx 0)
  have hx1 := abs_lt.mp (hx 1)
  have hx2 := abs_lt.mp (hx 2)
  have hy0 := abs_lt.mp (hy 0)
  have hy1 := abs_lt.mp (hy 1)
  have hy2 := abs_lt.mp (hy 2)
  norm_num [prismVertex, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hy0 hy1 hy2
  fin_cases c <;> norm_num [prismVertex, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hx0 hx1 hx2
  all_goals
    constructor
    · linarith [hx0.1, hx0.2, hy0.1, hy0.2]
    · have ha : |2 * (y 2 - x 2)| < y 1 - x 1 := by
        apply abs_lt.mpr
        constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2, hy1.1, hy1.2, hy2.1, hy2.2]
      simpa [abs_mul] using ha

/-- The `(-1,2,0)` outer cell witnesses the positive second normalized cone
from every vertex cell in an inner shell. -/
theorem normalizedPrismCell_second_cone {r R : ℝ} (hr : 0 ≤ r) (hgap : r + 1 ≤ R)
    {c : Fin 8} {x y : Fin 3 → ℝ}
    (hx : x ∈ normalizedPrismCell (1 / 8) r c)
    (hy : y ∈ normalizedPrismCell (1 / 8) R 4) :
    y 0 - x 0 < 0 ∧ 2 * |y 2 - x 2| < y 1 - x 1 := by
  have hx0 := abs_lt.mp (hx 0)
  have hx1 := abs_lt.mp (hx 1)
  have hx2 := abs_lt.mp (hx 2)
  have hy0 := abs_lt.mp (hy 0)
  have hy1 := abs_lt.mp (hy 1)
  have hy2 := abs_lt.mp (hy 2)
  norm_num [prismVertex, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hy0 hy1 hy2
  fin_cases c <;> norm_num [prismVertex, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hx0 hx1 hx2
  all_goals
    constructor
    · linarith [hx0.1, hx0.2, hy0.1, hy0.2]
    · have ha : |2 * (y 2 - x 2)| < y 1 - x 1 := by
        apply abs_lt.mpr
        constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2, hy1.1, hy1.2, hy2.1, hy2.2]
      simpa [abs_mul] using ha


/-- An outer vertex above the prism, with the same first-coordinate sign as
an inner vertex, witnesses the positive third normalized cone. -/
theorem normalizedPrismCell_third_cone {r R : ℝ} (hr : 0 ≤ r) (hgap : r + 1 ≤ R)
    {c d : Fin 8} {x y : Fin 3 → ℝ}
    (hsign : prismVertex d 0 = prismVertex c 0)
    (hvzero : prismVertex d 1 = 0) (hwone : prismVertex d 2 = 1)
    (hx : x ∈ normalizedPrismCell (1 / 8) r c)
    (hy : y ∈ normalizedPrismCell (1 / 8) R d) :
    |y 0 - x 0| + |y 1 - x 1| < 2 * (y 2 - x 2) := by
  have hx0 := abs_lt.mp (hx 0)
  have hx1 := abs_lt.mp (hx 1)
  have hx2 := abs_lt.mp (hx 2)
  have hy0 := abs_lt.mp (hy 0)
  have hy1 := abs_lt.mp (hy 1)
  have hy2 := abs_lt.mp (hy 2)
  rw [hsign] at hy0
  rw [hvzero] at hy1
  rw [hwone] at hy2
  have hs : |y 0 - x 0| < R - r + 1 / 4 := by
    rcases prismVertex_first c with hc | hc <;> rw [hc] at hx0 hy0 <;>
      apply abs_lt.mpr <;> constructor <;>
      linarith [hx0.1, hx0.2, hy0.1, hy0.2]
  have hvErr : |(y 1 - x 1) - (-(r * prismVertex c 1))| < 1 / 4 := by
    apply abs_lt.mpr
    constructor <;> linarith [hx1.1, hx1.2, hy1.1, hy1.2]
  have hv : |y 1 - x 1| < |r * prismVertex c 1| + 1 / 4 := by
    calc
      |y 1 - x 1| = |((y 1 - x 1) - (-(r * prismVertex c 1))) +
          (-(r * prismVertex c 1))| := by congr 1; ring
      _ ≤ |(y 1 - x 1) - (-(r * prismVertex c 1))| +
          |-(r * prismVertex c 1)| := abs_add_le _ _
      _ < |r * prismVertex c 1| + 1 / 4 := by rw [abs_neg]; linarith
  have hvertex := (prismVertex_bounds c).2
  have hw : prismVertex c 2 ≤ |prismVertex c 2| := le_abs_self _
  have hmargin : |r * prismVertex c 1| + 2 * (r * prismVertex c 2) ≤ 2 * r := by
    rw [abs_mul, abs_of_nonneg hr]
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hvertex), mul_nonneg hr (sub_nonneg.mpr hw)]
  linarith [hx2.1, hx2.2, hy2.1, hy2.2]


/-- The index of the centrally symmetric prism vertex. -/
def prismVertexOpposite (c : Fin 8) : Fin 8 := ![5, 4, 7, 6, 1, 0, 3, 2] c

lemma prismVertex_opposite (c : Fin 8) (i : Fin 3) :
    prismVertex (prismVertexOpposite c) i = -prismVertex c i := by
  fin_cases c <;> fin_cases i
  all_goals first
    | change (0 : ℝ) = -0
    | change (1 : ℝ) = -(-1)
    | change (-1 : ℝ) = -1
    | change (2 : ℝ) = -(-2)
    | change (-2 : ℝ) = -2
  all_goals norm_num

/-- Reflection carries each open vertex cell to its centrally symmetric cell. -/
lemma normalizedPrismCell_neg {ε r : ℝ} {c : Fin 8} {x : Fin 3 → ℝ}
    (hx : x ∈ normalizedPrismCell ε r c) :
    -x ∈ normalizedPrismCell ε r (prismVertexOpposite c) := by
  intro i
  have hi := hx i
  simpa only [Pi.neg_apply, prismVertex_opposite, mul_neg, neg_sub_neg, abs_sub_comm] using hi

/-- The centrally reflected first witness gives the negative first cone. -/
theorem normalizedPrismCell_first_cone_neg {r R : ℝ} (hr : 0 ≤ r) (hgap : r + 1 ≤ R)
    {c : Fin 8} {x y : Fin 3 → ℝ}
    (hx : x ∈ normalizedPrismCell (1 / 8) r c)
    (hy : y ∈ normalizedPrismCell (1 / 8) R 5) :
    0 < x 0 - y 0 ∧ 2 * |x 2 - y 2| < x 1 - y 1 := by
  have hy' : -y ∈ normalizedPrismCell (1 / 8) R 0 := by
    simpa [prismVertexOpposite, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] using
      normalizedPrismCell_neg hy
  simpa only [Pi.neg_apply, neg_sub_neg] using
    normalizedPrismCell_first_cone hr hgap (normalizedPrismCell_neg hx) hy'

/-- The centrally reflected second witness gives the negative second cone. -/
theorem normalizedPrismCell_second_cone_neg {r R : ℝ} (hr : 0 ≤ r) (hgap : r + 1 ≤ R)
    {c : Fin 8} {x y : Fin 3 → ℝ}
    (hx : x ∈ normalizedPrismCell (1 / 8) r c)
    (hy : y ∈ normalizedPrismCell (1 / 8) R 1) :
    x 0 - y 0 < 0 ∧ 2 * |x 2 - y 2| < x 1 - y 1 := by
  have hy' : -y ∈ normalizedPrismCell (1 / 8) R 4 := by
    simpa [prismVertexOpposite, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] using
      normalizedPrismCell_neg hy
  simpa only [Pi.neg_apply, neg_sub_neg] using
    normalizedPrismCell_second_cone hr hgap (normalizedPrismCell_neg hx) hy'

/-- A lower outer vertex with the same first-coordinate sign witnesses the
negative third normalized cone. -/
theorem normalizedPrismCell_third_cone_neg {r R : ℝ} (hr : 0 ≤ r) (hgap : r + 1 ≤ R)
    {c d : Fin 8} {x y : Fin 3 → ℝ}
    (hsign : prismVertex d 0 = prismVertex c 0)
    (hvzero : prismVertex d 1 = 0) (hwneg : prismVertex d 2 = -1)
    (hx : x ∈ normalizedPrismCell (1 / 8) r c)
    (hy : y ∈ normalizedPrismCell (1 / 8) R d) :
    |x 0 - y 0| + |x 1 - y 1| < 2 * (x 2 - y 2) := by
  have hsign' : prismVertex (prismVertexOpposite d) 0 =
      prismVertex (prismVertexOpposite c) 0 := by simpa [prismVertex_opposite] using congrArg Neg.neg hsign
  have hv' : prismVertex (prismVertexOpposite d) 1 = 0 := by simp [prismVertex_opposite, hvzero]
  have hw' : prismVertex (prismVertexOpposite d) 2 = 1 := by simp [prismVertex_opposite, hwneg]
  simpa only [Pi.neg_apply, neg_sub_neg] using
    normalizedPrismCell_third_cone hr hgap hsign' hv' hw'
      (normalizedPrismCell_neg hx) (normalizedPrismCell_neg hy)

end ParetoPeeling.Thm81
