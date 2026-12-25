import ParetoPeeling.Steps.Thm81.UpperPeelingBounds

/-! Subadditivity of chain height over finite covers. -/

open Set
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A chain in a union splits into chains in the two sets. -/
theorem chainHeight_union_le {α : Type*} (r : α → α → Prop) (s t : Set α) :
    (s ∪ t).chainHeight r ≤ s.chainHeight r + t.chainHeight r := by
  rw [Set.chainHeight_eq_iSup]
  apply iSup_le
  intro C
  have heq : C.val = (C.val ∩ s) ∪ (C.val ∩ t) := by
    ext x
    constructor
    · intro hx
      rcases C.property.1 hx with hs | ht
      · exact Or.inl ⟨hx, hs⟩
      · exact Or.inr ⟨hx, ht⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  calc
    C.val.encard = ((C.val ∩ s) ∪ (C.val ∩ t)).encard := congrArg Set.encard heq
    _ ≤ (C.val ∩ s).encard + (C.val ∩ t).encard := Set.encard_union_le _ _
    _ ≤ s.chainHeight r + t.chainHeight r := add_le_add
      (Set.encard_le_chainHeight_of_isChain s _ inter_subset_right
        (C.property.2.mono inter_subset_left))
      (Set.encard_le_chainHeight_of_isChain t _ inter_subset_right
        (C.property.2.mono inter_subset_left))

/-- A finite cover bounds chain height by the sum of the covering heights. -/
theorem chainHeight_finset_biUnion_le {α ι : Type*} (r : α → α → Prop)
    (I : Finset ι) (S : ι → Set α) :
    (⋃ i ∈ I, S i).chainHeight r ≤ ∑ i ∈ I, (S i).chainHeight r := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Finset.sum_insert hi]
    exact (chainHeight_union_le r (S i) (⋃ j ∈ I, S j)).trans (add_le_add_right ih _)

/-- The peeling height at a query is bounded by the orthant chain height
of cloud points in the signed cone based at that query. -/
theorem heightReal_le_local_orthant_chainHeight {d : ℕ} (i : Fin d) (s : Bool)
    {A : Set (Space d)} (hA : A.Finite) (x : Space d) :
    heightReal linfNorm A x ≤ (((signedConeOrthantMap i s ''
      {z | z ∈ A ∧ z - x ∈ linfCone i s}).chainHeight (· ≤ ·)).toNat : ℝ) := by
  let B : Set (Space d) := {z | z ∈ A ∧ z - x ∈ linfCone i s}
  have hB : B.Finite := hA.subset (fun _ hz => hz.1)
  have ht : (signedConeOrthantMap i s '' B).chainHeight (· ≤ ·) ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite _ _ (hB.image _)
  have hm := ENat.toNat_le_toNat (coneLongestChain_le_orthant_chainHeight i s B) ht
  have hh := height_toNat_le_add_coneLongestChain i s hA x 0
  have hh' : (height linfNorm A x).toNat ≤ (coneLongestChain (linfCone i s) B).toNat := by
    simpa [B] using hh
  change ((height linfNorm A x).toNat : ℝ) ≤ _
  exact_mod_cast hh'.trans hm

end ParetoPeeling.HigherDim
