import ParetoPeeling.Steps.Thm81.PrismShellContainment

/-! Containment of prism cells in normalized coordinate boxes. -/

open Set

namespace ParetoPeeling.HigherDim

/-- Every normalized coordinate of a prism shell cell is bounded by twice
its shell radius plus three times its cell radius. -/
theorem abs_coord_le_of_mem_prismShellCell {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) {n : ℕ} {t : Bool} {a : Fin d}
    {s : Bool} {x : Space d} (hx : x ∈ prismShellCell i j h ε n t a s) (k : Fin d) :
    |x k| ≤ 2 * (((n : ℝ) + 1) * h) + 3 * ε := by
  obtain ⟨_, hi, hj, hother, _⟩ := prismShellCell_vertex_bounds i j hji h ε hh hε n t a s hx
  have hr : 0 ≤ ((n : ℝ) + 1) * h := by positivity
  by_cases hki : k = i
  · simpa only [hki] using (show |x i| ≤ 2 * (((n : ℝ) + 1) * h) + 3 * ε by linarith)
  · by_cases hkj : k = j
    · simpa only [hkj] using hj
    · have hk := hother k hki hkj
      have hj0 := abs_nonneg (x j)
      linarith

/-- A normalized box containing the outer shell contains every translated
physical cell of the annulus. -/
theorem physicalPrismCell_subset_of_normalized_outer_radius {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {U : Set (Space d)} (a : Space d)
    {δ R h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hU : ∀ x : Space d, (∀ k, |x k| < R) → a + prismLinear i j δ x ∈ U)
    {r m ℓ : ℕ} (hℓ : ℓ < m)
    (houter : 2 * ((r + m : ℕ) : ℝ) * h + 3 * ε < R)
    (t : Bool) (b : Fin d) (s : Bool) {z : Space d}
    (hz : z ∈ physicalPrismCell i j δ h ε (r + ℓ) t b s) : a + z ∈ U := by
  obtain ⟨x, hx, rfl⟩ := hz
  apply hU
  intro k
  have hk := abs_coord_le_of_mem_prismShellCell i j hji hh hε hx k
  have hn : ((r + ℓ : ℕ) : ℝ) + 1 ≤ ((r + m : ℕ) : ℝ) := by
    exact_mod_cast (show r + ℓ + 1 ≤ r + m by omega)
  have hm := mul_le_mul_of_nonneg_right hn hh
  nlinarith

end ParetoPeeling.HigherDim
