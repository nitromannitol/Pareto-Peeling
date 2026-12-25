import ParetoPeeling.Steps.Thm81.GridAsymptotics

/-! Occupancy bounds for distinct cells of an ordered grid chain. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A union bound over coordinatewise ordered sequences of distinct grid
cells. Repeated cell indices are excluded so the occupancy events in each
candidate sequence are independent. -/
theorem poisson_real_injective_ordered_grid_le {d n r : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : (Fin d → Fin n) → Set (Space d))
    (hB : ∀ a, MeasurableSet (B a)) (hfin : ∀ a, μ (B a) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (E : Set Ω)
    (hE : E ⊆ {ω | ∃ f : Fin r → Fin d → Fin n,
      (∀ j, Monotone (fun i => f i j)) ∧ Function.Injective f ∧
      ∀ i, (X ω ∩ B (f i)).Nonempty})
    (c : ℝ) (hc : 0 ≤ c) (hsmall : ∀ a, (μ (B a)).toReal ≤ c) :
    P.real E ≤ ((Nat.multichoose n r) ^ d : ℕ) * c ^ r := by
  classical
  let O := {f : Fin r → Fin d → Fin n // ∀ j, Monotone (fun i => f i j)}
  let I := {f : O // Function.Injective f.1}
  let C : I → Fin r → Set (Space d) := fun f i => B (f.1.1 i)
  have hsub : E ⊆ {ω | ∃ f : I, ∀ i, (X ω ∩ C f i).Nonempty} := by
    intro ω hω
    obtain ⟨f, hmono, hinj, hocc⟩ := hE hω
    exact ⟨⟨⟨f, hmono⟩, hinj⟩, hocc⟩
  have hcand := poisson_real_candidate_cells_uniform_le hX C
    (fun a i => hB _) (fun a i => hfin _)
    (fun a i j hij => hdisj (fun h => hij (a.2 h))) E hsub c
    (fun a i => hsmall _)
  have hcard : Fintype.card I ≤ (Nat.multichoose n r) ^ d :=
    (Fintype.card_subtype_le _).trans (card_ordered_grid_sequences_le d n r)
  calc
    P.real E ≤ (Fintype.card I : ℝ) * c ^ r := hcand
    _ ≤ ((Nat.multichoose n r) ^ d : ℕ) * c ^ r := by
      gcongr

end ParetoPeeling.HigherDim
