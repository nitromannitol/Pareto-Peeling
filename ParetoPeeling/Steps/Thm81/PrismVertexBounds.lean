import ParetoPeeling.Steps.Thm81.PrismWitness

/-! Bounds for the thickened tangential cross-polytope of prism vertices. -/

namespace ParetoPeeling.HigherDim

/-- Points near a tangential prism vertex obey the weighted cross-polytope
bounds required by the strict witness construction. -/
theorem prism_inner_vertex_bounds {d : ℕ} (i j a : Fin d) (hji : j ≠ i)
    (r ε : ℝ) (hr : 0 ≤ r) (t : Bool) (x : Space d)
    (hnear : ∀ k, k ≠ i →
      |x k - r * (if k = a then boolSgn t * (if k = j then 2 else 1) else 0)| ≤ ε) :
    |x j| ≤ 2 * r + ε ∧
    (∀ k, k ≠ i → k ≠ j → |x j| + 2 * |x k| ≤ 2 * r + 3 * ε) ∧
    (∀ k l, k ≠ i → l ≠ i → k ≠ j → l ≠ j → k ≠ l →
      |x k| + |x l| ≤ r + 2 * ε) := by
  have hc (k : Fin d) (hki : k ≠ i) :
      |x k| ≤ (if k = a then if k = j then 2 * r else r else 0) + ε := by
    have h := abs_add_le (x k - r * (if k = a then boolSgn t * (if k = j then 2 else 1) else 0))
      (r * (if k = a then boolSgn t * (if k = j then 2 else 1) else 0))
    have heq : x k - r * (if k = a then boolSgn t * (if k = j then 2 else 1) else 0) +
        r * (if k = a then boolSgn t * (if k = j then 2 else 1) else 0) = x k := by ring
    rw [heq] at h
    have hn := hnear k hki
    have hcenter : |r * (if k = a then boolSgn t * (if k = j then 2 else 1) else 0)| =
        (if k = a then if k = j then 2 * r else r else 0) := by
      split_ifs <;> simp [abs_mul, abs_of_nonneg hr, boolSgn_abs]
      all_goals ring
    rw [hcenter] at h
    linarith
  constructor
  · have h := hc j hji
    by_cases hja : j = a
    · rw [if_pos hja, if_pos rfl] at h
      linarith
    · rw [if_neg hja] at h
      linarith
  constructor
  · intro k hki hkj
    have hj := hc j hji
    have hk := hc k hki
    by_cases hja : j = a
    · rw [if_pos hja, if_pos rfl] at hj
      have hka : k ≠ a := by intro he; exact hkj (he.trans hja.symm)
      rw [if_neg hka] at hk
      linarith
    · rw [if_neg hja] at hj
      by_cases hka : k = a
      · rw [if_pos hka, if_neg hkj] at hk
        linarith
      · rw [if_neg hka] at hk
        linarith
  · intro k l hki hli hkj hlj hkl
    have hk := hc k hki
    have hl := hc l hli
    by_cases hka : k = a
    · rw [if_pos hka, if_neg hkj] at hk
      have hla : l ≠ a := by intro he; exact hkl (hka.trans he.symm)
      rw [if_neg hla] at hl
      linarith
    · rw [if_neg hka] at hk
      by_cases hla : l = a
      · rw [if_pos hla, if_neg hlj] at hl
        linarith
      · rw [if_neg hla] at hl
        linarith

end ParetoPeeling.HigherDim
