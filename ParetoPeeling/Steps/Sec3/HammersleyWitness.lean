import ParetoPeeling.Steps.Sec3.HammersleyUpdate

/-! # Increasing subsequence witnesses for Hammersley particles

Each particle carries an increasing subsequence whose length is its rank in
the current finite configuration.
-/

namespace ParetoPeeling

/-- Every particle in a finite evolution comes from an update and has an
increasing-subsequence witness of its current rank. -/
theorem hammersleyEvolve_particle_witness {α : Type} [LinearOrder α]
    (points : List α) (hnd : points.Nodup) :
    (∀ a ∈ hammersleyEvolve ∅ points, a ∈ points) ∧
    ∀ a ∈ hammersleyEvolve ∅ points, ∃ selected : List α,
      selected.Sublist points ∧ selected.Pairwise (· < ·) ∧
      selected.length = ((hammersleyEvolve ∅ points).filter (fun y => y ≤ a)).card ∧
      ∀ y ∈ selected, y ≤ a := by
  classical
  induction points using List.reverseRecOn with
  | nil => simp [hammersleyEvolve]
  | append_singleton xs x ih =>
    have hnd' := List.nodup_append.mp hnd
    have hx : x ∉ xs := by
      intro hx
      exact hnd'.2.2 x hx x (by simp) rfl
    obtain ⟨hsupport, hwitness⟩ := ih hnd'.1
    let A := hammersleyEvolve ∅ xs
    have hxA : x ∉ A := fun h => hx (hsupport x h)
    have hevolve : hammersleyEvolve ∅ (xs ++ [x]) = hammersleyUpdate A x := by
      simp [hammersleyEvolve, List.foldl_append, A]
    rw [hevolve]
    constructor
    · intro a ha
      have ha' := hammersleyUpdate_subset_insert A x ha
      rcases Finset.mem_insert.mp ha' with rfl | haA
      · simp
      · exact List.mem_append.mpr (Or.inl (hsupport a haA))
    · intro a ha
      by_cases hax : a = x
      · subst a
        let L := A.filter (fun y => y < x)
        have hAx : A.filter (fun y => y ≤ x) = L := by
          ext y
          simp only [L, Finset.mem_filter]
          constructor
          · rintro ⟨hyA, hyx⟩
            have hne : y ≠ x := fun h => hxA (h ▸ hyA)
            exact ⟨hyA, lt_of_le_of_ne hyx hne⟩
          · rintro ⟨hyA, hyx⟩
            exact ⟨hyA, hyx.le⟩
        by_cases hL : L.Nonempty
        · let p := L.max' hL
          have hpL : p ∈ L := Finset.max'_mem L hL
          have hpA : p ∈ A := (Finset.mem_filter.mp hpL).1
          have hpx : p < x := (Finset.mem_filter.mp hpL).2
          have hpfilter : A.filter (fun y => y ≤ p) = L := by
            ext y
            simp only [L, Finset.mem_filter]
            constructor
            · rintro ⟨hyA, hyp⟩
              exact ⟨hyA, hyp.trans_lt hpx⟩
            · rintro ⟨hyA, hyx⟩
              exact ⟨hyA, Finset.le_max' L y (Finset.mem_filter.mpr ⟨hyA, hyx⟩)⟩
          obtain ⟨selected, hsub, hinc, hlen, hbound⟩ := hwitness p hpA
          refine ⟨selected ++ [x], hsub.append (List.Sublist.refl [x]), ?_, ?_, ?_⟩
          · apply List.pairwise_append.mpr
            refine ⟨hinc, List.pairwise_singleton _ _, ?_⟩
            intro y hy z hz
            have hzx : z = x := by simpa using hz
            subst z
            exact (hbound y hy).trans_lt hpx
          · rw [List.length_append, List.length_singleton, hlen,
              card_hammersleyUpdate_filter_le_self A x hxA, hAx, hpfilter]
          · intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact ((hbound y hy).trans_lt hpx).le
            · have he : y = x := by simpa using hy
              subst y
              exact le_rfl
        · have hLempty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
          refine ⟨[x], ?_, List.pairwise_singleton _ _, ?_, ?_⟩
          · simp
          · rw [List.length_singleton, card_hammersleyUpdate_filter_le_self A x hxA, hAx, hLempty]
            simp
          · intro y hy
            have he : y = x := by simpa using hy
            subst y
            exact le_rfl
      · have haA : a ∈ A := by
          have hmem := hammersleyUpdate_subset_insert A x ha
          rcases Finset.mem_insert.mp hmem with h | h
          · exact (hax h).elim
          · exact h
        obtain ⟨selected, hsub, hinc, hlen, hbound⟩ := hwitness a haA
        refine ⟨selected, hsub.trans (List.sublist_append_left xs [x]), hinc, ?_, hbound⟩
        rw [hammersleyUpdate_filter_le_existing A x a hxA haA]
        exact hlen

/-- The number of particles equals the length of an increasing subsequence
of the update points. -/
theorem exists_increasing_sublist_eq_hammersleyEvolve_card
    {α : Type} [LinearOrder α] (points : List α) (hnd : points.Nodup) :
    ∃ selected : List α, selected.Sublist points ∧ selected.Pairwise (· < ·) ∧
      selected.length = (hammersleyEvolve ∅ points).card := by
  classical
  let A := hammersleyEvolve ∅ points
  by_cases hA : A.Nonempty
  · let a := A.max' hA
    have ha : a ∈ A := Finset.max'_mem A hA
    obtain ⟨selected, hsub, hinc, hlen, _⟩ := (hammersleyEvolve_particle_witness points hnd).2 a ha
    have hfilter : A.filter (fun y => y ≤ a) = A := by
      apply Finset.filter_true_of_mem
      intro y hy
      exact Finset.le_max' A y hy
    refine ⟨selected, hsub, hinc, ?_⟩
    change selected.length = A.card
    rw [← hfilter]
    exact hlen
  · have hAempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    refine ⟨[], List.nil_sublist points, List.Pairwise.nil, ?_⟩
    change 0 = A.card
    simp [hAempty]

/-- The Hammersley particle count is the maximum length of an increasing
subsequence of a list of distinct update points. -/
theorem hammersleyEvolve_card_is_longest_increasing_sublist
    {α : Type} [LinearOrder α] [NoMinOrder α] (points : List α) (hnd : points.Nodup) :
    ∃ selected : List α, selected.Sublist points ∧ selected.Pairwise (· < ·) ∧
      selected.length = (hammersleyEvolve ∅ points).card ∧
      ∀ other : List α, other.Sublist points → other.Pairwise (· < ·) →
        other.length ≤ selected.length := by
  obtain ⟨selected, hsub, hinc, hlen⟩ := exists_increasing_sublist_eq_hammersleyEvolve_card points hnd
  refine ⟨selected, hsub, hinc, hlen, ?_⟩
  intro other hother hotherinc
  rw [hlen]
  exact increasing_sublist_length_le_hammersleyEvolve_card other points hother hotherinc hnd

end ParetoPeeling
