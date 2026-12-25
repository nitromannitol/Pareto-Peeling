import ParetoPeeling.Proofs.Sec8.Thm81Cells

/-! Containment of prism shell cells in the thin domain. -/

open MeasureTheory Set

namespace ParetoPeeling.Thm81

/-- Every coordinate of a normalized shell vertex has magnitude at most two. -/
theorem prismVertex_coord_abs_le_two (c : Fin 8) (i : Fin 3) :
    |prismVertex c i| ≤ 2 := by
  fin_cases c <;> fin_cases i <;> norm_num [prismVertex, Matrix.cons_val_two]

/-- A cell around a vertex of radius `r` fits in a cube of radius `2r + ε`. -/
theorem normalizedPrismCell_abs_lt {ε r : ℝ} (hr : 0 ≤ r) {c : Fin 8}
    {x : Fin 3 → ℝ} (hx : x ∈ normalizedPrismCell ε r c) (i : Fin 3) :
    |x i| < 2 * r + ε := by
  have htri : |x i| ≤ |x i - r * prismVertex c i| + |r * prismVertex c i| := by
    calc
      |x i| = |(x i - r * prismVertex c i) + r * prismVertex c i| := by congr 1; ring
      _ ≤ |x i - r * prismVertex c i| + |r * prismVertex c i| := abs_add_le _ _
  have hv := prismVertex_coord_abs_le_two c i
  rw [abs_mul, abs_of_nonneg hr] at htri
  have hxi := hx i
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hv)]

/-- A physical shell cell lies inside the thin domain if its scaled outer
    radius is strictly less than one. -/
theorem prismCell_subset_thinDomain {δ h ε : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (ℓ : ℕ) (c : Fin 8)
    (hfit : h * (2 * ((ℓ : ℝ) + 1) + ε) < 1) :
    prismCell δ h ε ℓ c ⊆ thinDomain δ := by
  intro x hx
  have hr : 0 ≤ (ℓ : ℝ) + 1 := by positivity
  have h0 := normalizedPrismCell_abs_lt hr hx 0
  have h1 := normalizedPrismCell_abs_lt hr hx 1
  have h2 := normalizedPrismCell_abs_lt hr hx 2
  simp [prismCoordinates, Matrix.cons_val_two, abs_div, abs_of_pos hh,
    abs_of_pos (mul_pos hδ hh)] at h0 h1 h2
  have h0' := (div_lt_iff₀ (mul_pos hδ hh)).mp h0
  have h1' := (div_lt_iff₀ hh).mp h1
  have h2' := (div_lt_iff₀ hh).mp h2
  have hm := mul_lt_mul_of_pos_left hfit hδ
  simp only [thinDomain, Set.mem_setOf_eq]
  constructor
  · nlinarith
  constructor <;> nlinarith

end ParetoPeeling.Thm81
