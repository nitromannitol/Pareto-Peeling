import ParetoPeeling.Steps.Thm81.TalagrandDistance

/-! # Convex distance under coordinate coding

A set of coded points controls the original convex distance when each coded
point admits an original witness agreeing on all coded agreements.
-/

open Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- A coordinate code gives an upper bound for the original convex distance
if every point of the comparison set can be lifted with all its agreements. -/
theorem talagrandConvexDistance_le_of_agreement_lifts
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type} [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]
    (f : ∀ i, α i → β i) (A : Set (∀ i, α i)) (K : Set (∀ i, β i))
    (hA : A.Nonempty) (hK : K.Nonempty) (x : ∀ i, α i)
    (hlift : ∀ y ∈ K, ∃ z ∈ A, ∀ i, f i (x i) = y i → x i = z i) :
    talagrandConvexDistance A x ≤ talagrandConvexDistance K (fun i => f i (x i)) := by
  classical
  unfold talagrandConvexDistance at ⊢
  apply csSup_le
  · obtain ⟨a, ha⟩ := hA
    refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
    · intro i
      exact le_rfl
    · simp
    · simp [Set.Nonempty.image_const ⟨a, ha⟩]
  · rintro t ⟨w, hw, hn, rfl⟩
    apply le_talagrandConvexDistance_of_weight K hK (fun i => f i (x i)) w hw hn
    intro y hy
    obtain ⟨z, hz, hagree⟩ := hlift y hy
    have hbelow : BddBelow ((fun z : ∀ i, α i =>
        ∑ i, if x i ≠ z i then w i else 0) '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact Finset.sum_nonneg fun i hi => by split <;> simp_all
    calc
      _ ≤ ∑ i, if x i ≠ z i then w i else 0 := csInf_le hbelow ⟨z, hz, rfl⟩
      _ ≤ ∑ i, if f i (x i) ≠ y i then w i else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases he : f i (x i) = y i
        · rw [if_neg (not_not.mpr (hagree i he)), if_neg (not_not.mpr he)]
        · rw [if_pos he]
          split <;> simp_all

end ParetoPeeling.HigherDim
