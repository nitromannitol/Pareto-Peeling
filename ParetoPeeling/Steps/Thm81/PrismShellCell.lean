import ParetoPeeling.Steps.Thm81.PrismVertexBounds
import ParetoPeeling.Steps.Thm81.IsotropicShellCellMeasure

/-! Coordinate boxes about the normalized thin-prism shell vertices. -/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace ParetoPeeling.HigherDim

/-- The normalized shell vertex with a longitudinal sign and signed
weighted tangential coordinate. -/
noncomputable def prismShellCenter {d : ℕ} (i j : Fin d) (h : ℝ) (n : ℕ)
    (t : Bool) (a : Fin d) (s : Bool) : Fin d → ℝ := fun k =>
  if k = i then (((n : ℝ) + 1) * h) * boolSgn t
  else (((n : ℝ) + 1) * h) *
    (if k = a then boolSgn s * (if k = j then 2 else 1) else 0)

/-- A closed coordinate box about a normalized prism shell vertex. -/
def prismShellCell {d : ℕ} (i j : Fin d) (h ε : ℝ) (n : ℕ)
    (t : Bool) (a : Fin d) (s : Bool) : Set (Space d) :=
  {x | ∀ k, |x k - prismShellCenter i j h n t a s k| ≤ ε}

/-- The normalized prism shell cells are closed and hence measurable. -/
theorem isClosed_prismShellCell {d : ℕ} (i j : Fin d) (h ε : ℝ) (n : ℕ)
    (t : Bool) (a : Fin d) (s : Bool) : IsClosed (prismShellCell i j h ε n t a s) := by
  have heq : prismShellCell i j h ε n t a s =
      ⋂ k : Fin d, {x : Space d | |x k - prismShellCenter i j h n t a s k| ≤ ε} := by
    ext x
    simp [prismShellCell]
  rw [heq]
  apply isClosed_iInter
  intro k
  exact isClosed_le (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).sub continuous_const).abs)
    continuous_const

theorem measurableSet_prismShellCell {d : ℕ} (i j : Fin d) (h ε : ℝ) (n : ℕ)
    (t : Bool) (a : Fin d) (s : Bool) : MeasurableSet (prismShellCell i j h ε n t a s) :=
  (isClosed_prismShellCell i j h ε n t a s).measurableSet

/-- A normalized prism shell cell has the volume of a coordinate box. -/
theorem volume_prismShellCell {d : ℕ} (i j : Fin d) (h ε : ℝ) (hε : 0 ≤ ε)
    (n : ℕ) (t : Bool) (a : Fin d) (s : Bool) :
    (volume (prismShellCell i j h ε n t a s)).toReal = (2 * ε) ^ d := by
  let c := prismShellCenter i j h n t a s
  have hset : prismShellCell i j h ε n t a s =
      (WithLp.ofLp : Space d → (Fin d → ℝ)) ⁻¹' Set.Icc (fun k => c k - ε) (fun k => c k + ε) := by
    ext x
    simp only [prismShellCell, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    constructor
    · intro hx
      constructor <;> intro k <;> have hk := abs_le.mp (hx k) <;> dsimp [c] at * <;> linarith
    · rintro ⟨hl, hu⟩ k
      apply abs_le.mpr
      constructor <;> dsimp [c] at * <;> linarith [hl k, hu k]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet]
  rw [Real.volume_Icc_pi_toReal (by intro k; linarith)]
  simp_rw [show ∀ k, (c k + ε) - (c k - ε) = 2 * ε from fun k => by ring]
  simp

/-- Every normalized prism shell cell has finite volume. -/
theorem volume_prismShellCell_lt_top {d : ℕ} (i j : Fin d) (h ε : ℝ)
    (n : ℕ) (t : Bool) (a : Fin d) (s : Bool) :
    volume (prismShellCell i j h ε n t a s) < ∞ := by
  let c := prismShellCenter i j h n t a s
  have hset : prismShellCell i j h ε n t a s =
      (WithLp.ofLp : Space d → (Fin d → ℝ)) ⁻¹' Set.Icc (fun k => c k - ε) (fun k => c k + ε) := by
    ext x
    simp only [prismShellCell, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    constructor
    · intro hx
      constructor <;> intro k <;> have hk := abs_le.mp (hx k) <;> dsimp [c] at * <;> linarith
    · rintro ⟨hl, hu⟩ k
      apply abs_le.mpr
      constructor <;> dsimp [c] at * <;> linarith [hl k, hu k]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet]
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

/-- Points in a shell cell obey the longitudinal and tangential bounds
used to choose all outer signed-cone witnesses. -/
theorem prismShellCell_vertex_bounds {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (h ε : ℝ) (hh : 0 ≤ h) (hε : 0 ≤ ε) (n : ℕ) (t : Bool) (a : Fin d) (s : Bool)
    {x : Space d} (hx : x ∈ prismShellCell i j h ε n t a s) :
    let r := ((n : ℝ) + 1) * h
    |x i - boolSgn t * r| ≤ ε ∧ |x i| ≤ r + ε ∧
    |x j| ≤ 2 * r + 3 * ε ∧
    (∀ k, k ≠ i → k ≠ j → |x j| + 2 * |x k| ≤ 2 * r + 3 * ε) ∧
    (∀ k l, k ≠ i → l ≠ i → k ≠ j → l ≠ j → k ≠ l →
      |x k| + |x l| ≤ r + 2 * ε) := by
  dsimp only
  let r : ℝ := ((n : ℝ) + 1) * h
  have hr : 0 ≤ r := mul_nonneg (by positivity) hh
  have hxi : |x i - boolSgn t * r| ≤ ε := by
    have hi := hx i
    simpa [prismShellCenter, r, mul_comm] using hi
  have hxib : |x i| ≤ r + ε := by
    have hh' := abs_add_le (x i - boolSgn t * r) (boolSgn t * r)
    have heq : x i - boolSgn t * r + boolSgn t * r = x i := by ring
    rw [heq, abs_mul, boolSgn_abs, one_mul, abs_of_nonneg hr] at hh'
    linarith
  have hnear : ∀ k, k ≠ i →
      |x k - r * (if k = a then boolSgn s * (if k = j then 2 else 1) else 0)| ≤ ε := by
    intro k hk
    simpa [prismShellCenter, r, hk] using hx k
  obtain ⟨hj, hpair, htriple⟩ := prism_inner_vertex_bounds i j a hji r ε hr s x hnear
  refine ⟨hxi, hxib, ?_, hpair, htriple⟩
  linarith

end ParetoPeeling.HigherDim
