import ParetoPeeling.Steps.Thm81.PrismShellCell

/-! Separation of normalized prism shell cells. -/

open Set

namespace ParetoPeeling.HigherDim

/-- Distinct shell radii or longitudinal signs separate prism cells. -/
theorem prismShellCell_disjoint_of_longitudinal {d : ℕ} (i j : Fin d)
    {h ε : ℝ} (hh : 0 < h) (hgap : 2 * ε < h)
    (n m : ℕ) (t u : Bool) (a b : Fin d) (s v : Bool)
    (hne : (n, t) ≠ (m, u)) :
    Disjoint (prismShellCell i j h ε n t a s) (prismShellCell i j h ε m u b v) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxn := abs_le.mp (hx i)
  have hym := abs_le.mp (hy i)
  simp only [prismShellCenter, ite_true] at hxn hym
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  by_cases htu : t = u
  · subst u
    have hnm : n = m := by
      by_contra hnm
      rcases lt_or_gt_of_ne hnm with hlt | hgt
      · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        cases t <;> simp [boolSgn] at hxn hym <;> nlinarith
      · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hgt
        cases t <;> simp [boolSgn] at hxn hym <;> nlinarith
    exact hne (by subst m; rfl)
  · cases t <;> cases u <;> simp_all [boolSgn] <;> nlinarith

/-- On one longitudinal shell, distinct tangential vertices have disjoint cells. -/
theorem prismShellCell_disjoint_of_tangential {d : ℕ} (i j : Fin d)
    {h ε : ℝ} (hh : 0 < h) (hgap : 2 * ε < h)
    (n : ℕ) (t : Bool) (a b : Fin d) (hai : a ≠ i) (s v : Bool)
    (hne : (a, s) ≠ (b, v)) :
    Disjoint (prismShellCell i j h ε n t a s) (prismShellCell i j h ε n t b v) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxa := abs_le.mp (hx a)
  have hya := abs_le.mp (hy a)
  simp only [prismShellCenter, if_neg hai, ite_true] at hxa
  simp only [prismShellCenter, if_neg hai] at hya
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  by_cases hab : a = b
  · subst b
    simp only [ite_true] at hya
    have hsv : s ≠ v := by intro he; exact hne (by subst v; rfl)
    by_cases haj : a = j <;> cases s <;> cases v <;>
      simp_all [boolSgn] <;> nlinarith
  · simp only [hab, ↓reduceIte, mul_zero, sub_zero] at hya
    by_cases haj : a = j <;> cases s <;> simp_all [boolSgn] <;> nlinarith

/-- Distinct valid prism shell vertex labels give disjoint coordinate boxes. -/
theorem prismShellCell_disjoint {d : ℕ} (i j : Fin d)
    {h ε : ℝ} (hh : 0 < h) (hgap : 2 * ε < h)
    (n m : ℕ) (t u : Bool) (a b : Fin d) (hai : a ≠ i) (s v : Bool)
    (hne : (n, t, a, s) ≠ (m, u, b, v)) :
    Disjoint (prismShellCell i j h ε n t a s) (prismShellCell i j h ε m u b v) := by
  by_cases hlong : (n, t) = (m, u)
  · have hn : n = m := congrArg Prod.fst hlong
    have ht : t = u := congrArg Prod.snd hlong
    subst m
    subst u
    apply prismShellCell_disjoint_of_tangential i j hh hgap n t a b hai s v
    intro he
    apply hne
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨trivial, trivial, he.1, he.2⟩
  · exact prismShellCell_disjoint_of_longitudinal i j hh hgap n m t u a b s v hlong

end ParetoPeeling.HigherDim
