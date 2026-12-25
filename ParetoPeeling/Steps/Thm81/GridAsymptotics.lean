import ParetoPeeling.Steps.Thm81.OrderedGridCount
import Mathlib.Data.Nat.Choose.Bounds

/-! Factorial bounds for ordered grid-cell sequences. -/

namespace ParetoPeeling.HigherDim

/-- The one-dimensional stars-and-bars count has the factorial upper bound
needed when the grid mesh tends to zero. -/
theorem multichoose_div_pow_le (n r : ℕ) (hn : 0 < n) :
    (Nat.multichoose n r : ℝ) / (n : ℝ) ^ r ≤
      (1 + (r : ℝ) / n) ^ r / (r.factorial : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h := Nat.choose_le_pow_div (α := ℝ) r (n + r - 1)
  rw [← Nat.multichoose_eq] at h
  have hbase : ((n + r - 1 : ℕ) : ℝ) ≤ n + r := by
    exact_mod_cast Nat.sub_le (n + r) 1
  have hpow : (((n + r - 1 : ℕ) : ℝ) ^ r) ≤ ((n : ℝ) + r) ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
  calc
    (Nat.multichoose n r : ℝ) / (n : ℝ) ^ r ≤
        (((n : ℝ) + r) ^ r / (r.factorial : ℝ)) / (n : ℝ) ^ r :=
      div_le_div_of_nonneg_right (h.trans (div_le_div_of_nonneg_right hpow hf.le)) (pow_nonneg hn'.le _)
    _ = (1 + (r : ℝ) / n) ^ r / (r.factorial : ℝ) := by
      have heq : (1 : ℝ) + (r : ℝ) / n = ((n : ℝ) + r) / n := by
        field_simp
      rw [heq, div_pow]
      ring

end ParetoPeeling.HigherDim
