import ParetoPeeling.Steps.Sec3.HammersleyStationaryCharacteristic

/-! # Counting particles in spatial partitions

Particles contributed in disjoint intervals can be summed against the total
source-free particle count.
-/

namespace ParetoPeeling

/-- Counts of subsets lying in successive half-open intervals sum to at
most the count of their common containing set. -/
theorem sum_card_interval_subsets_le {α : Type} [LinearOrder α]
    (k : ℕ) (p : ℕ → α) (hp : Monotone p) (D : Finset α) (B : ℕ → Finset α)
    (hsub : ∀ i ∈ Finset.range k, (B i).filter (fun y => p i < y ∧ y ≤ p (i + 1)) ⊆ D) :
    (∑ i ∈ Finset.range k, ((B i).filter (fun y => p i < y ∧ y ≤ p (i + 1))).card) ≤ D.card := by
  classical
  let F (i : ℕ) := (B i).filter (fun y => p i < y ∧ y ≤ p (i + 1))
  have hdisj : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro y hyi hyj
    obtain ⟨_, hli, hui⟩ := Finset.mem_filter.mp hyi
    obtain ⟨_, hlj, huj⟩ := Finset.mem_filter.mp hyj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hpij : p (i + 1) ≤ p j := hp (by omega)
      exact (not_lt_of_ge (hui.trans hpij)) hlj
    · have hpji : p (j + 1) ≤ p i := hp (by omega)
      exact (not_lt_of_ge (huj.trans hpji)) hli
  have hbig : (Finset.range k).biUnion F ⊆ D := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hy
    exact hsub i hi hyi
  have h := Finset.card_le_card hbig
  rw [Finset.card_biUnion hdisj] at h
  exact h

/-- Counts of finitely many disjoint interval subsets sum to at most the
cardinality of a common containing set. -/
theorem sum_card_disjoint_interval_subsets_le {α ι : Type} [LinearOrder α]
    [Fintype ι] [DecidableEq ι] (l u : ι → α) (D : Finset α) (B : ι → Finset α)
    (hsep : ∀ i j, i ≠ j → u i ≤ l j ∨ u j ≤ l i)
    (hsub : ∀ i, (B i).filter (fun y => l i < y ∧ y ≤ u i) ⊆ D) :
    (∑ i, ((B i).filter (fun y => l i < y ∧ y ≤ u i)).card) ≤ D.card := by
  classical
  let F (i : ι) := (B i).filter (fun y => l i < y ∧ y ≤ u i)
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro y hyi hyj
    obtain ⟨_, hli, hui⟩ := Finset.mem_filter.mp hyi
    obtain ⟨_, hlj, huj⟩ := Finset.mem_filter.mp hyj
    rcases hsep i j hij with h | h
    · exact (not_lt_of_ge (hui.trans h)) hlj
    · exact (not_lt_of_ge (huj.trans h)) hli
  have hbig : (Finset.univ : Finset ι).biUnion F ⊆ D := by
    intro y hy
    obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hy
    exact hsub i hyi
  have h := Finset.card_le_card hbig
  rw [Finset.card_biUnion hdisj] at h
  exact h

end ParetoPeeling
