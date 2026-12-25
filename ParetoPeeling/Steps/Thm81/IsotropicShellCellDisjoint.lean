import ParetoPeeling.Steps.Thm81.IsotropicShellCellMeasure

/-! Disjointness of the cells around distinct isotropic shell vertices. -/

open Set

namespace ParetoPeeling.HigherDim

/-- If the shell spacing exceeds twice the cell radius, distinct signed
vertices, including vertices on different shells, have disjoint cells. -/
theorem isotropicShellCell_disjoint {d : ℕ} {h ε : ℝ} (hh : 0 < h)
    (hgap : 2 * ε < h) (n m : ℕ) (i j : Fin d) (s t : Bool)
    (hne : (n, i, s) ≠ (m, j, t)) :
    Disjoint (isotropicShellCell h ε n i s) (isotropicShellCell h ε m j t) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxn := abs_le.mp (hx i)
  have hym := abs_le.mp (hy i)
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  by_cases hij : i = j
  · subst j
    simp only [ite_true] at hxn hym
    by_cases hst : s = t
    · subst t
      have hnm : n = m := by
        by_contra hnm
        rcases lt_or_gt_of_ne hnm with hlt | hgt
        · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
          cases s <;> simp [boolSgn] at hxn hym <;> nlinarith
        · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hgt
          cases s <;> simp [boolSgn] at hxn hym <;> nlinarith
      exact hne (by subst m; rfl)
    · cases s <;> cases t <;> simp_all [boolSgn] <;> nlinarith
  · simp only [ite_true] at hxn
    simp only [hij, ↓reduceIte, mul_zero, sub_zero] at hym
    cases s <;> simp [boolSgn] at hxn <;> nlinarith

end ParetoPeeling.HigherDim
