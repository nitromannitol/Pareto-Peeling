import ParetoPeeling.Steps.Thm81.PrismThicknessCover

/-! Uniform containment of thin prisms in coordinate boxes. -/

open Set

namespace ParetoPeeling.HigherDim

/-- The normalized prism map does not enlarge a coordinate box when the
thickness is at most one. -/
theorem prismLinear_coord_lt {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : Space d)
    (hz : ∀ k, |z k| < R) (k : Fin d) :
    |(prismLinear i j δ z) k| < R := by
  have hprod : |δ * z i| ≤ |z i| := by
    rw [abs_mul, abs_of_nonneg hδ]
    nlinarith [abs_nonneg (z i)]
  by_cases hki : k = i
  · subst k
    rw [prismLinear_first, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := abs_add_le (δ * z i) (z j)
    have hi := hz i
    have hj := hz j
    linarith
  · by_cases hkj : k = j
    · subst k
      rw [prismLinear_second i j hji, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h := abs_sub (z j) (δ * z i)
      have hi := hz i
      have hj := hz j
      linarith
    · simpa [prismLinear_other i j k hki hkj] using hz k

/-- All thin prisms with a common center and radius lie inside the same
coordinate box, uniformly in the thickness. -/
theorem openPrism_subset_coordinate_box {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (a : Space d) {δ R : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    openPrism i j a δ R ⊆ {x | ∀ k, |(x - a) k| < R} := by
  rintro x ⟨z, hz, rfl⟩ k
  simpa using prismLinear_coord_lt i j hji hδ hδ1 z hz k

/-- Every interior point admits a radius that contains all its sufficiently
thin prisms in the domain. -/
theorem exists_uniform_openPrism_subset {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {U : Set (Space d)} (hU : IsOpen U) {a : Space d} (ha : a ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → openPrism i j a δ R ⊆ U := by
  obtain ⟨R, hR, hbox⟩ := exists_coordinate_box_subset_of_isOpen hU ha
  exact ⟨R, hR, fun δ hδ hδ1 x hx => hbox x
    (openPrism_subset_coordinate_box i j hji a hδ hδ1 hx)⟩

end ParetoPeeling.HigherDim
