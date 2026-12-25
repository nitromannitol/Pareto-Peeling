import ParetoPeeling.Steps.Thm81.PhysicalPrismCells

/-! Coordinate-box containment for thin-prism shell cells. -/

open Set

namespace ParetoPeeling.HigherDim

/-- Physical prism shell cells fit inside a coordinate box with radius
at most twice the shell radius plus three times the cell radius. -/
theorem abs_coord_le_of_mem_physicalPrismCell {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {δ h ε : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    {n : ℕ} {t : Bool} {a : Fin d} {s : Bool} {z : Space d}
    (hz : z ∈ physicalPrismCell i j δ h ε n t a s) (k : Fin d) :
    |z k| ≤ 2 * (((n : ℝ) + 1) * h) + 3 * ε := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨_, hi, hj, hother, _⟩ := prismShellCell_vertex_bounds i j hji h ε hh hε n t a s hx
  have hr : 0 ≤ ((n : ℝ) + 1) * h := by positivity
  have hmul : δ * |x i| ≤ |x i| := by nlinarith [abs_nonneg (x i)]
  by_cases hki : k = i
  · subst k
    rw [prismLinear_first, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb := abs_add_le (δ * x i) (x j)
    rw [abs_mul, abs_of_nonneg hδ] at hb
    linarith
  · by_cases hkj : k = j
    · subst k
      rw [prismLinear_second i j hji, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb := abs_sub (x j) (δ * x i)
      rw [abs_mul, abs_of_nonneg hδ] at hb
      linarith
    · rw [prismLinear_other i j k hki hkj]
      have hk := hother k hki hkj
      have hj0 := abs_nonneg (x j)
      linarith

/-- If the outermost prism shell fits in a coordinate box about its center,
all of its translated cells lie in the containing domain. -/
theorem physicalPrismCell_translated_subset_of_outer_radius {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {U : Set (Space d)} (a : Space d)
    {δ R h ε : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hU : ∀ z : Space d, (∀ k, |(z - a) k| < R) → z ∈ U)
    {r m ℓ : ℕ} (hℓ : ℓ < m)
    (houter : 2 * ((r + m : ℕ) : ℝ) * h + 3 * ε < R)
    (t : Bool) (b : Fin d) (s : Bool) {z : Space d}
    (hz : z ∈ physicalPrismCell i j δ h ε (r + ℓ) t b s) : a + z ∈ U := by
  apply hU
  intro k
  have hk := abs_coord_le_of_mem_physicalPrismCell i j hji hδ hδ1 hh hε hz k
  have hn : ((r + ℓ : ℕ) : ℝ) + 1 ≤ ((r + m : ℕ) : ℝ) := by
    exact_mod_cast (show r + ℓ + 1 ≤ r + m by omega)
  have hm := mul_le_mul_of_nonneg_right hn hh
  have heq : a + z - a = z := by abel
  rw [heq]
  nlinarith

end ParetoPeeling.HigherDim
