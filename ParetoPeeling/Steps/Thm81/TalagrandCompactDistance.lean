import ParetoPeeling.Steps.Thm81.TalagrandWeightedTopology
import ParetoPeeling.Steps.Thm81.TalagrandCompactInf
import ParetoPeeling.Steps.Thm81.TalagrandDistance

/-! # Convex distance to a compact set

The convex distance to a nonempty compact set is lower semicontinuous on
finite products of Hausdorff spaces.
-/

open Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The convex distance to a nonempty compact set is lower semicontinuous. -/
theorem lowerSemicontinuous_talagrandConvexDistance
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)] (A : Set (∀ i, α i))
    (hA : IsCompact A) (hne : A.Nonempty) :
    LowerSemicontinuous (talagrandConvexDistance A) := by
  classical
  let W := {w : ι → ℝ // (∀ i, 0 ≤ w i) ∧ (∑ i, (w i)^2) ≤ 1}
  let F : W → (∀ i, α i) → ℝ := fun w x =>
    sInf ((fun y : ∀ i, α i => ∑ i, if x i ≠ y i then w.1 i else 0) '' A)
  haveI : Nonempty W := ⟨⟨fun _ => 0, by simp⟩⟩
  have hbdd (x : ∀ i, α i) : BddAbove (Set.range fun w : W => F w x) := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hbelow : BddBelow ((fun y : ∀ i, α i =>
        ∑ i, if x i ≠ y i then w.1 i else 0) '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      apply Finset.sum_nonneg
      intro i hi
      split
      · exact w.2.1 i
      · exact le_rfl
    have hsep : ∀ y ∈ A, F w x ≤
        ∑ i, if x i ≠ y i then w.1 i else 0 := by
      intro y hy
      exact csInf_le hbelow ⟨y, hy, rfl⟩
    exact (le_talagrandConvexDistance_of_weight A hne x w.1 w.2.1 w.2.2
      (F w x) hsep).trans (talagrandConvexDistance_le_card A hne x)
  have hlsc (w : W) : LowerSemicontinuous (F w) := by
    letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
    letI : Nonempty A := hne.to_subtype
    have hmap : Continuous (fun p : (∀ i, α i) × A => (p.1, (p.2 : ∀ i, α i))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hcost : LowerSemicontinuous (fun p : (∀ i, α i) × A =>
        ∑ i, if p.1 i ≠ p.2.1 i then w.1 i else 0) := by
      exact (lowerSemicontinuous_weighted_disagreement w.1 w.2.1).comp hmap
    have hmin := lowerSemicontinuous_sInf_compact
      (fun p : (∀ i, α i) × A => ∑ i, if p.1 i ≠ p.2.1 i then w.1 i else 0) hcost
    convert hmin using 1
    funext x
    apply congrArg sInf
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
  have hrepr : talagrandConvexDistance A = fun x => ⨆ w : W, F w x := by
    funext x
    unfold talagrandConvexDistance
    change sSup _ = sSup (Set.range fun w : W => F w x)
    congr 1
    ext z
    constructor
    · rintro ⟨w, hw, hn, rfl⟩
      exact ⟨⟨w, hw, hn⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2.1, w.2.2, rfl⟩
  rw [hrepr]
  exact lowerSemicontinuous_ciSup hbdd hlsc

end ParetoPeeling.HigherDim
