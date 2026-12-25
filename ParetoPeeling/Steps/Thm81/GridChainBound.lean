import ParetoPeeling.Steps.Thm81.InjectiveGridBound
import ParetoPeeling.Steps.Thm81.PoissonCollisions

/-! Chain-event bounds with an explicit repeated-cell error. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- An ordered chain in a labelled finite partition either occupies distinct
cells or produces a cell containing two points. The latter event is controlled
by the sum of squared cell intensities. -/
theorem poisson_real_ordered_chain_grid_le {d n r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (A : Set (Space d))
    (B : (Fin d → Fin n) → Set (Space d)) (label : Space d → Fin d → Fin n)
    (hB : ∀ a, MeasurableSet (B a)) (hfin : ∀ a, μ (B a) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hlabel : ∀ x ∈ A, x ∈ B (label x))
    (hmono : ∀ x ∈ A, ∀ y ∈ A, (∀ j, x j ≤ y j) → ∀ j, label x j ≤ label y j)
    (c : ℝ) (hc : 0 ≤ c) (hsmall : ∀ a, (μ (B a)).toReal ≤ c) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ A) ∧ (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ((Nat.multichoose n r) ^ d : ℕ) * c ^ r + ∑ a, (μ (B a)).toReal ^ 2 := by
  classical
  let E : Set Ω := {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ A) ∧ (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)}
  let G : Set Ω := {ω | ∃ f : Fin r → Fin d → Fin n,
      (∀ j, Monotone (fun i => f i j)) ∧ Function.Injective f ∧
      ∀ i, (X ω ∩ B (f i)).Nonempty}
  let D : (Fin d → Fin n) → Set Ω := fun a => {ω | 2 ≤ (X ω ∩ B a).encard}
  have hsub : E ⊆ G ∪ ⋃ a, D a := by
    intro ω hω
    obtain ⟨x, hxinj, hxmem, hxmono⟩ := hω
    by_cases hi : Function.Injective (fun i => label (x i))
    · left
      refine ⟨fun i => label (x i), ?_, hi, ?_⟩
      · intro j i k hik
        exact hmono _ (hxmem i).2 _ (hxmem k).2 (hxmono i k hik) j
      · intro i
        exact ⟨x i, (hxmem i).1, hlabel _ (hxmem i).2⟩
    · right
      simp only [Function.Injective, not_forall] at hi
      obtain ⟨i, j, heq, hne⟩ := hi
      apply mem_iUnion.mpr
      refine ⟨label (x i), ?_⟩
      change 2 ≤ (X ω ∩ B (label (x i))).encard
      rw [← Set.encard_pair (fun h => hne (hxinj h))]
      apply Set.encard_le_encard
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, mem_inter_iff]
      exact ⟨⟨(hxmem i).1, hlabel _ (hxmem i).2⟩,
        ⟨(hxmem j).1, heq ▸ hlabel _ (hxmem j).2⟩⟩
  have hg : P.real G ≤ ((Nat.multichoose n r) ^ d : ℕ) * c ^ r :=
    poisson_real_injective_ordered_grid_le hX B hB hfin hdisj G (Subset.rfl) c hc hsmall
  have hd : P.real (⋃ a, D a) ≤ ∑ a, (μ (B a)).toReal ^ 2 := by
    calc
      _ ≤ ∑ a, P.real (D a) := measureReal_iUnion_fintype_le D
      _ ≤ _ := Finset.sum_le_sum fun a _ => poisson_real_count_ge_two_le hX (B a) (hB a) (hfin a)
  calc
    P.real E ≤ P.real (G ∪ ⋃ a, D a) := measureReal_mono hsub
    _ ≤ P.real G + P.real (⋃ a, D a) := measureReal_union_le _ _
    _ ≤ _ := add_le_add hg hd

end ParetoPeeling.HigherDim
