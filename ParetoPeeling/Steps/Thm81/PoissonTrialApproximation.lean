import ParetoPeeling.Steps.Thm81.PoissonCellReconstruction

/-! Approximation of Poisson chain events by singleton-cell trial events. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Every event concerning a Poisson chain length differs from the
corresponding singleton-trial event only when some cell contains two points. -/
theorem poisson_chain_event_approximated_by_trials {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (C : ι → Set (Space d))
    (hC : ∀ i, MeasurableSet (C i)) (hfin : ∀ i, μ (C i) < ∞)
    (r : Space d → Space d → Prop) (p : ℕ → Prop) :
    let E := {ω | p (((X ω ∩ ⋃ i, C i).chainHeight r).toNat)}
    let F := {ω | p (trialChainRank (trialOutputRel r)
      (Set.range (Sum.inl : Space d → Space d ⊕ Unit))
      (fun i => singletonCellOutput (X ω ∩ C i)))}
    P.real E ≤ P.real F + ∑ i, (μ (C i)).toReal ^ 2 ∧
    P.real F ≤ P.real E + ∑ i, (μ (C i)).toReal ^ 2 := by
  classical
  dsimp only
  let E : Set Ω := {ω | p (((X ω ∩ ⋃ i, C i).chainHeight r).toNat)}
  let F : Set Ω := {ω | p (trialChainRank (trialOutputRel r)
    (Set.range (Sum.inl : Space d → Space d ⊕ Unit))
    (fun i => singletonCellOutput (X ω ∩ C i)))}
  let G : Set Ω := {ω | ∃ i, 2 ≤ (X ω ∩ C i).encard}
  have heq : ∀ ω ∉ G, ω ∈ E ↔ ω ∈ F := by
    intro ω hω
    have hn : ∀ i, (X ω ∩ C i).encard ≤ 1 := by
      intro i
      have hi : ¬ (2 : ℕ∞) ≤ (X ω ∩ C i).encard := fun h => hω ⟨i, h⟩
      simpa using lt_of_not_ge hi
    have h := singletonCellOutput_trialChainRank_eq r (X ω) C hn
    simp only [E, F, mem_setOf_eq, h]
  have hEF : E ⊆ F ∪ G := by
    intro ω hω
    by_cases hg : ω ∈ G
    · exact Or.inr hg
    · exact Or.inl ((heq ω hg).mp hω)
  have hFE : F ⊆ E ∪ G := by
    intro ω hω
    by_cases hg : ω ∈ G
    · exact Or.inr hg
    · exact Or.inl ((heq ω hg).mpr hω)
  have hG : P.real G ≤ ∑ i, (μ (C i)).toReal ^ 2 :=
    poisson_real_some_cell_count_ge_two_le hX C hC hfin
  constructor
  · exact (measureReal_mono hEF).trans ((measureReal_union_le F G).trans (by linarith [hG]))
  · exact (measureReal_mono hFE).trans ((measureReal_union_le E G).trans (by linarith [hG]))

end ParetoPeeling.HigherDim
