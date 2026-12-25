import ParetoPeeling.Steps.Thm81.TalagrandEventBound

/-! # Elementary properties of Talagrand's convex distance

These bounds apply to finite products with arbitrary coordinate spaces.
-/

open MeasureTheory Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The convex distance from a nonempty set is nonnegative. -/
theorem talagrandConvexDistance_nonneg
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (hA : A.Nonempty) (x : ∀ i, α i) :
    0 ≤ talagrandConvexDistance A x := by
  apply le_talagrandConvexDistance_of_weight A hA x (fun _ => 0)
  · intro i
    exact le_rfl
  · simp
  · intro y hy
    simp

/-- The convex distance vanishes on the set itself. -/
theorem talagrandConvexDistance_eq_zero_of_mem
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) {x : ∀ i, α i} (hx : x ∈ A) :
    talagrandConvexDistance A x = 0 := by
  apply le_antisymm
  · unfold talagrandConvexDistance
    apply csSup_le
    · refine ⟨0, ?_⟩
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · intro i
        exact le_rfl
      · simp
      · simp [Set.Nonempty.image_const ⟨x, hx⟩]
    · rintro z ⟨w, hw, hn, rfl⟩
      have hb : BddBelow ((fun y : ∀ i, α i => ∑ i, if x i ≠ y i then w i else 0) '' A) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        apply Finset.sum_nonneg
        intro i hi
        split <;> simp_all
      have h := csInf_le hb ⟨x, hx, rfl⟩
      simpa using h
  · exact talagrandConvexDistance_nonneg A ⟨x, hx⟩ x

/-- The convex distance is bounded by the number of coordinates. -/
theorem talagrandConvexDistance_le_card
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (hA : A.Nonempty) (x : ∀ i, α i) :
    talagrandConvexDistance A x ≤ Fintype.card ι := by
  obtain ⟨y, hy⟩ := hA
  unfold talagrandConvexDistance
  apply csSup_le
  · refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
    · intro i
      exact le_rfl
    · simp
    · simp [Set.Nonempty.image_const ⟨y, hy⟩]
  · rintro z ⟨w, hw, hn, rfl⟩
    have hb : BddBelow ((fun y : ∀ i, α i => ∑ i, if x i ≠ y i then w i else 0) '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      apply Finset.sum_nonneg
      intro i hi
      split <;> simp_all
    calc
      _ ≤ ∑ i, if x i ≠ y i then w i else 0 := csInf_le hb ⟨y, hy, rfl⟩
      _ ≤ ∑ i : ι, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hs : (w i)^2 ≤ ∑ j, (w j)^2 :=
          Finset.single_le_sum (fun j hj => sq_nonneg (w j)) (Finset.mem_univ i)
        have hwone : w i ≤ 1 := by nlinarith [hw i, sq_nonneg (w i - 1)]
        split <;> linarith
      _ = Fintype.card ι := by simp

end ParetoPeeling.HigherDim
