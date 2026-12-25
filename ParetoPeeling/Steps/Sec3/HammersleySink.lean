import ParetoPeeling.Steps.Sec3.HammersleyUpdate

/-! # A left boundary sink for Hammersley particles

The sink removes the leftmost particle when the configuration is nonempty.
-/

namespace ParetoPeeling

/-- Remove the leftmost particle, leaving the empty configuration unchanged. -/
noncomputable def hammersleySink {α : Type} [LinearOrder α] (A : Finset α) : Finset α := by
  classical
  exact if h : A.Nonempty then A.erase (A.min' h) else A

/-- A sink removes particles but never creates them. -/
theorem hammersleySink_subset {α : Type} [LinearOrder α] (A : Finset α) :
    hammersleySink A ⊆ A := by
  classical
  dsimp only [hammersleySink]
  split
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

/-- A particle inserted strictly to the left of a configuration is removed
by the next sink event. -/
theorem hammersleySink_insert_of_first {α : Type} [LinearOrder α]
    (A : Finset α) (a : α) (hfirst : ∀ b ∈ A, a < b) :
    hammersleySink (insert a A) = A := by
  classical
  have ha : a ∉ A := fun ha => lt_irrefl a (hfirst a ha)
  have hne : (insert a A).Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
  have hmin : (insert a A).min' hne = a := by
    apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    apply Finset.le_min'
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_rfl
    · exact (hfirst b hb).le
  simp only [hammersleySink, dif_pos hne, hmin]
  exact Finset.erase_insert ha

/-- Recording the particle removed by a nonempty sink allows the original
configuration to be recovered by reinsertion. -/
theorem insert_min_hammersleySink {α : Type} [LinearOrder α]
    (A : Finset α) (hA : A.Nonempty) :
    insert (A.min' hA) (hammersleySink A) = A := by
  classical
  simp only [hammersleySink, dif_pos hA]
  exact Finset.insert_erase (Finset.min'_mem A hA)

/-- Applying the same sink to nested configurations preserves inclusion. -/
theorem hammersleySink_mono {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) : hammersleySink A ⊆ hammersleySink B := by
  classical
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    simp only [hammersleySink, dif_pos hA, dif_pos hB]
    intro x hx
    have hxA := Finset.mem_of_mem_erase hx
    have hxB := hAB hxA
    apply Finset.mem_erase.mpr
    refine ⟨?_, hxB⟩
    intro hxb
    have hmin : B.min' hB ≤ A.min' hA :=
      Finset.min'_le B _ (hAB (Finset.min'_mem A hA))
    have hmax : A.min' hA ≤ x := Finset.min'_le A x hxA
    have heq : x = A.min' hA := le_antisymm (hxb ▸ hmin) hmax
    exact (Finset.mem_erase.mp hx).1 heq
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simp [hammersleySink]

/-- The sink removes one particle exactly when the configuration is nonempty. -/
theorem card_hammersleySink_add {α : Type} [LinearOrder α] (A : Finset α) :
    (hammersleySink A).card + (if A.Nonempty then 1 else 0) = A.card := by
  classical
  by_cases hA : A.Nonempty
  · have ha : A.min' hA ∈ A := Finset.min'_mem _ _
    have hc : 0 < A.card := Finset.card_pos.mpr hA
    simp only [hammersleySink, dif_pos hA, if_pos hA, Finset.card_erase_of_mem ha]
    omega
  · simp [hammersleySink, hA]

/-- Below a cutoff the sink removes one particle if and only if at least one
particle was below that cutoff. -/
theorem card_hammersleySink_filter_le_add {α : Type} [LinearOrder α]
    (A : Finset α) (r : α) :
    ((hammersleySink A).filter (fun y => y ≤ r)).card +
      (if ∃ y ∈ A, y ≤ r then 1 else 0) = (A.filter (fun y => y ≤ r)).card := by
  classical
  by_cases hA : A.Nonempty
  · have ha : A.min' hA ∈ A := Finset.min'_mem _ _
    by_cases hr : ∃ y ∈ A, y ≤ r
    · obtain ⟨y, hy, hyr⟩ := hr
      have ham : A.min' hA ≤ r := (Finset.min'_le A y hy).trans hyr
      have haf : A.min' hA ∈ A.filter (fun y => y ≤ r) := Finset.mem_filter.mpr ⟨ha, ham⟩
      have hc : 0 < (A.filter (fun y => y ≤ r)).card := Finset.card_pos.mpr ⟨_, haf⟩
      simp only [hammersleySink, dif_pos hA, Finset.filter_erase, if_pos (show ∃ y ∈ A, y ≤ r from ⟨y, hy, hyr⟩),
        Finset.card_erase_of_mem haf]
      omega
    · have ham : A.min' hA ∉ A.filter (fun y => y ≤ r) := by
        intro h
        exact hr ⟨_, ha, (Finset.mem_filter.mp h).2⟩
      simp [hammersleySink, hA, hr, Finset.filter_erase, Finset.erase_eq_of_notMem ham]
  · have hr : ¬ ∃ y ∈ A, y ≤ r := by
      rintro ⟨y, hy, _⟩
      exact hA ⟨y, hy⟩
    simp [hammersleySink, hA, hr]

end ParetoPeeling
