import ParetoPeeling.Steps.Sec8.Thm81

/-! Normalized cells at the eight vertices of a diamond-prism shell. -/

open MeasureTheory Set

namespace ParetoPeeling.Thm81

/-- The eight normalized shell vertices, in `(s, v, w)` coordinates. -/
def prismVertex (c : Fin 8) : Fin 3 → ℝ :=
  ![![1, 2, 0], ![1, -2, 0], ![1, 0, 1], ![1, 0, -1],
    ![-1, 2, 0], ![-1, -2, 0], ![-1, 0, 1], ![-1, 0, -1]] c

/-- The open normalized cell of coordinate radius `ε` around vertex `r · v`. -/
def normalizedPrismCell (ε r : ℝ) (c : Fin 8) : Set (Fin 3 → ℝ) :=
  {x | ∀ i, |x i - r * prismVertex c i| < ε}

/-- Every normalized cell is open. -/
theorem isOpen_normalizedPrismCell (ε r : ℝ) (c : Fin 8) :
    IsOpen (normalizedPrismCell ε r c) := by
  have hs : normalizedPrismCell ε r c = ⋂ i : Fin 3,
      {x : Fin 3 → ℝ | |x i - r * prismVertex c i| < ε} := by
    ext x; simp [normalizedPrismCell]
  rw [hs]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const

/-- The first coordinate of each vertex is a sign. -/
theorem prismVertex_first (c : Fin 8) : prismVertex c 0 = 1 ∨ prismVertex c 0 = -1 := by
  fin_cases c <;> simp [prismVertex]

/-- The vertex coordinates satisfy the diamond-prism bounds. -/
theorem prismVertex_bounds (c : Fin 8) :
    |prismVertex c 0| ≤ 1 ∧ |prismVertex c 1| + 2 * |prismVertex c 2| ≤ 2 := by
  fin_cases c <;> norm_num [prismVertex, Matrix.cons_val_two]

/-- Different vertices differ by at least one in some coordinate. -/
theorem prismVertex_separated {c c' : Fin 8} (h : c ≠ c') :
    ∃ i, 1 ≤ |prismVertex c i - prismVertex c' i| := by
  fin_cases c <;> fin_cases c' <;> norm_num at h
  all_goals first
    | (refine ⟨0, ?_⟩; norm_num [prismVertex, Matrix.cons_val_two]; done)
    | (refine ⟨1, ?_⟩; norm_num [prismVertex, Matrix.cons_val_two]; done)
    | (refine ⟨2, ?_⟩; norm_num [prismVertex, Matrix.cons_val_two])

/-- Cells on different integer shells are disjoint when the coordinate radius
    is less than half the inter-shell spacing. -/
theorem normalizedPrismCell_disjoint_of_ne_shell {ε : ℝ} (hε : ε ≤ 1 / 4)
    {ℓ ℓ' : ℕ} (hℓ : ℓ ≠ ℓ') (c c' : Fin 8) :
    Disjoint (normalizedPrismCell ε ((ℓ : ℝ) + 1) c)
      (normalizedPrismCell ε ((ℓ' : ℝ) + 1) c') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hp : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg _
  have hp' : 0 ≤ (ℓ' : ℝ) := Nat.cast_nonneg _
  have hgap : (ℓ : ℝ) + 1 ≤ ℓ' ∨ (ℓ' : ℝ) + 1 ≤ ℓ := by
    rcases lt_or_gt_of_ne hℓ with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have h1 := abs_lt.mp (hx 0)
  have h2 := abs_lt.mp (hx' 0)
  rcases prismVertex_first c with hc | hc <;>
    rcases prismVertex_first c' with hc' | hc' <;>
    rw [hc] at h1 <;> rw [hc'] at h2 <;> rcases hgap with hgap | hgap <;> nlinarith

/-- Distinct vertex cells on the same positive integer shell are disjoint. -/
theorem normalizedPrismCell_disjoint_of_ne_vertex {ε : ℝ} (hε : ε ≤ 1 / 4)
    (ℓ : ℕ) {c c' : Fin 8} (hc : c ≠ c') :
    Disjoint (normalizedPrismCell ε ((ℓ : ℝ) + 1) c)
      (normalizedPrismCell ε ((ℓ : ℝ) + 1) c') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi⟩ := prismVertex_separated hc
  have hr : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) ℓ; linarith
  have hlarge : (1 : ℝ) ≤ |((ℓ : ℝ) + 1) * prismVertex c i -
      ((ℓ : ℝ) + 1) * prismVertex c' i| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (ℓ : ℝ) + 1)]
    nlinarith
  have h1 := abs_lt.mp (hx i)
  have h2 := abs_lt.mp (hx' i)
  have hsmall : |((ℓ : ℝ) + 1) * prismVertex c i -
      ((ℓ : ℝ) + 1) * prismVertex c' i| < 2 * ε := by
    apply abs_lt.mpr
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

/-- All normalized vertex cells are pairwise disjoint across shells and vertices. -/
theorem normalizedPrismCell_disjoint {ε : ℝ} (hε : ε ≤ 1 / 4)
    {ℓ ℓ' : ℕ} {c c' : Fin 8} (h : (ℓ, c) ≠ (ℓ', c')) :
    Disjoint (normalizedPrismCell ε ((ℓ : ℝ) + 1) c)
      (normalizedPrismCell ε ((ℓ' : ℝ) + 1) c') := by
  by_cases hℓ : ℓ = ℓ'
  · subst ℓ'
    apply normalizedPrismCell_disjoint_of_ne_vertex hε ℓ
    intro heq
    apply h
    simp [heq]
  · exact normalizedPrismCell_disjoint_of_ne_shell hε hℓ c c'

/-- The normalized cells have volume `(2ε)^3`. -/
theorem volume_normalizedPrismCell (ε r : ℝ) (c : Fin 8) :
    volume (normalizedPrismCell ε r c) = ENNReal.ofReal (2 * ε) ^ 3 := by
  have hs : normalizedPrismCell ε r c = Set.pi Set.univ (fun i : Fin 3 =>
      Set.Ioo (r * prismVertex c i - ε) (r * prismVertex c i + ε)) := by
    ext x
    simp only [normalizedPrismCell, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Ioo]
    constructor <;> intro h i <;> have hi := h i
    · have hi' := abs_lt.mp hi
      constructor <;> linarith
    · apply abs_lt.mpr
      constructor <;> linarith [hi.1, hi.2]
  rw [hs, Real.volume_pi_Ioo]
  simp only [show ∀ i : Fin 3, r * prismVertex c i + ε - (r * prismVertex c i - ε) =
    2 * ε from fun i => by ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Coordinates scaled by the shell spacing and thin-domain width. -/
noncomputable def prismCoordinates (δ h : ℝ) (x : Space3) : Fin 3 → ℝ :=
  ![(x 0 - x 1) / (δ * h), (x 0 + x 1) / h, x 2 / h]

/-- The normalized coordinate map is measurable. -/
theorem measurable_prismCoordinates (δ h : ℝ) : Measurable (prismCoordinates δ h) := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [prismCoordinates, Matrix.cons_val_two] <;> fun_prop

/-- A physical cell is the preimage of a normalized shell cell. -/
def prismCell (δ h ε : ℝ) (ℓ : ℕ) (c : Fin 8) : Set Space3 :=
  prismCoordinates δ h ⁻¹' normalizedPrismCell ε ((ℓ : ℝ) + 1) c

/-- Physical shell cells are measurable. -/
theorem measurableSet_prismCell (δ h ε : ℝ) (ℓ : ℕ) (c : Fin 8) :
    MeasurableSet (prismCell δ h ε ℓ c) :=
  (isOpen_normalizedPrismCell ε ((ℓ : ℝ) + 1) c).measurableSet.preimage
    (measurable_prismCoordinates δ h)

/-- Physical shell cells are pairwise disjoint. -/
theorem prismCell_disjoint {δ h ε : ℝ} (hε : ε ≤ 1 / 4)
    {ℓ ℓ' : ℕ} {c c' : Fin 8} (hne : (ℓ, c) ≠ (ℓ', c')) :
    Disjoint (prismCell δ h ε ℓ c) (prismCell δ h ε ℓ' c') :=
  (normalizedPrismCell_disjoint hε hne).preimage _

end ParetoPeeling.Thm81
