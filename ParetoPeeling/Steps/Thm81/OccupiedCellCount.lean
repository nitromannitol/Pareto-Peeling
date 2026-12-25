import ParetoPeeling.Steps.Thm81.CellChains

/-! Lower chain bounds from the number of occupied ordered cells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The occupied cells in an ordered disjoint family supply distinct points
forming a cone chain. -/
theorem coneLongestChain_ge_occupied_cell_count {d n : ℕ} (K A : Set (Space d))
    (B : Fin n → Set (Space d))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (horder : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, ConeLE K x y) :
    {i : Fin n | (A ∩ B i).Nonempty}.encard ≤ coneLongestChain K A := by
  classical
  let I := {i : Fin n // (A ∩ B i).Nonempty}
  let x : I → Space d := fun i => Classical.choose i.property
  have hx (i : I) : x i ∈ A ∩ B i.1 := Classical.choose_spec i.property
  have hinj : Function.Injective x := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hx i).2 (hij ▸ (hx j).2)
  have hchain : IsChain (ConeLE K) (Set.range x) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i.1 ≠ j.1 := fun h => hne (congrArg x (Subtype.ext h))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (horder i.1 j.1 hlt (x i) (hx i).2 (x j) (hx j).2)
    · exact Or.inr (horder j.1 i.1 hgt (x j) (hx j).2 (x i) (hx i).2)
  have hsub : Set.range x ⊆ A := by
    rintro _ ⟨i, rfl⟩
    exact (hx i).1
  have hcard : {i : Fin n | (A ∩ B i).Nonempty}.encard ≤ (Set.range x).encard := by
    change ENat.card I ≤ (Set.range x).encard
    exact hinj.encard_range
  rw [coneLongestChain_eq_chainHeight]
  exact hcard.trans (Set.encard_le_chainHeight_of_isChain A _ hsub hchain)

end ParetoPeeling.HigherDim
