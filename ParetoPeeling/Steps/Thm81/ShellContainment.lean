import ParetoPeeling.Steps.Thm81.IsotropicShellGeometry

/-! Containment of isotropic shell cells in coordinate boxes. -/

open Set

namespace ParetoPeeling.HigherDim

/-- Every coordinate of a point in a shell cell is bounded by the shell
radius plus the cell radius. -/
theorem abs_coord_le_of_mem_isotropicShellCell {d : ℕ} {h ε : ℝ}
    (hh : 0 ≤ h) {ℓ : ℕ} {i : Fin d} {s : Bool} {z : Space d}
    (hz : z ∈ isotropicShellCell h ε ℓ i s) (j : Fin d) :
    |z j| ≤ ((ℓ : ℝ) + 1) * h + ε := by
  have hrad : 0 ≤ ((ℓ : ℝ) + 1) * h := by positivity
  have hv : |((ℓ : ℝ) + 1) * h * (if j = i then boolSgn s else 0)| ≤
      ((ℓ : ℝ) + 1) * h := by
    by_cases hji : j = i
    · subst j
      cases s <;> simp [boolSgn, abs_of_nonneg hrad]
    · simp [hji, hrad]
  have ht := abs_add_le (z j - ((ℓ : ℝ) + 1) * h * (if j = i then boolSgn s else 0))
    (((ℓ : ℝ) + 1) * h * (if j = i then boolSgn s else 0))
  have heq : z j - ((ℓ : ℝ) + 1) * h * (if j = i then boolSgn s else 0) +
      ((ℓ : ℝ) + 1) * h * (if j = i then boolSgn s else 0) = z j := by ring
  rw [heq] at ht
  have hzj := hz j
  linarith

/-- A collection of shells whose outer radius fits in a translated open
coordinate box is contained in any set containing that box. -/
theorem isotropicShellCell_translated_subset_of_outer_radius {d : ℕ}
    {U : Set (Space d)} (a : Space d) {R h ε : ℝ} (hh : 0 ≤ h)
    (hU : ∀ z : Space d, (∀ j, |(z - a) j| < R) → z ∈ U)
    {r m ℓ : ℕ} (hℓ : ℓ < m) (houter : ((r + m : ℕ) : ℝ) * h + ε < R)
    (i : Fin d) (s : Bool) {z : Space d}
    (hz : z ∈ isotropicShellCell h ε (r + ℓ) i s) : a + z ∈ U := by
  apply hU
  intro j
  have hj := abs_coord_le_of_mem_isotropicShellCell hh hz j
  have hn : ((r + ℓ : ℕ) : ℝ) + 1 ≤ ((r + m : ℕ) : ℝ) := by
    exact_mod_cast (show r + ℓ + 1 ≤ r + m by omega)
  have hm := mul_le_mul_of_nonneg_right hn hh
  have heq : a + z - a = z := by abel
  rw [heq]
  linarith

end ParetoPeeling.HigherDim
