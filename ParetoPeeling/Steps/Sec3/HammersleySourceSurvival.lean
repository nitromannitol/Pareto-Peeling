import ParetoPeeling.Steps.Sec3.HammersleySurvivingBarrier

/-! # Survival of initial Hammersley particles

Each finite event removes at most one initial particle. A sufficiently large
finite set of initial particles therefore contains a surviving particle.
-/

namespace ParetoPeeling

/-- A single update removes at most one particle from its input. -/
theorem card_sdiff_hammersleyUpdate_le_one {α : Type} [LinearOrder α]
    (A : Finset α) (x : α) : (A \ hammersleyUpdate A x).card ≤ 1 := by
  classical
  let R := A.filter (fun y => x < y)
  by_cases hR : R.Nonempty
  · have heq : hammersleyUpdate A x = insert x (A.erase (R.min' hR)) := by
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
      rw [dif_pos hR]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := Finset.mem_sdiff.mp ha
    have hb' := Finset.mem_sdiff.mp hb
    rw [heq] at ha' hb'
    have hea : a = R.min' hR := by
      by_contra hn
      exact ha'.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn, ha'.1⟩))
    have heb : b = R.min' hR := by
      by_contra hn
      exact hb'.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn, hb'.1⟩))
    exact hea.trans heb.symm
  · have heq : hammersleyUpdate A x = insert x A := by
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
      rw [dif_neg hR]
    have he : A \ hammersleyUpdate A x = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (heq ▸ Finset.subset_insert x A)
    rw [he]
    simp only [Finset.card_empty, Nat.zero_le]

/-- A sink removes at most one particle from its input. -/
theorem card_sdiff_hammersleySink_le_one {α : Type} [LinearOrder α]
    (A : Finset α) : (A \ hammersleySink A).card ≤ 1 := by
  classical
  by_cases hA : A.Nonempty
  · simp only [hammersleySink, dif_pos hA]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := Finset.mem_sdiff.mp ha
    have hb' := Finset.mem_sdiff.mp hb
    have hea : a = A.min' hA := by
      by_contra hn
      exact ha'.2 (Finset.mem_erase.mpr ⟨hn, ha'.1⟩)
    have heb : b = A.min' hA := by
      by_contra hn
      exact hb'.2 (Finset.mem_erase.mpr ⟨hn, hb'.1⟩)
    exact hea.trans heb.symm
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [he]

/-- A list of `n` events removes at most `n` of its initial particles. -/
theorem card_sdiff_hammersleySinkEvolve_le_length {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) :
    (A \ hammersleySinkEvolve A events).card ≤ events.length := by
  classical
  induction events generalizing A with
  | nil => simp [hammersleySinkEvolve]
  | cons e es ih =>
    let B := e.apply A
    have hstep : (A \ B).card ≤ 1 := by
      cases e with
      | update x => exact card_sdiff_hammersleyUpdate_le_one A x
      | sink => exact card_sdiff_hammersleySink_le_one A
    have hrest := ih B
    have hsub : A \ hammersleySinkEvolve B es ⊆ (A \ B) ∪ (B \ hammersleySinkEvolve B es) := by
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hx'.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx'.1, hxB⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    change (A \ hammersleySinkEvolve B es).card ≤ es.length + 1
    omega

/-- If the initial candidate set has more particles than events, one of its
particles survives the evolution. -/
theorem exists_surviving_hammersley_initial {α : Type} [LinearOrder α]
    (A S : Finset α) (hSA : S ⊆ A) (events : List (HammersleySinkEvent α))
    (hcard : events.length < S.card) : ∃ a ∈ S, a ∈ hammersleySinkEvolve A events := by
  classical
  by_contra hn
  have hsub : S ⊆ A \ hammersleySinkEvolve A events := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨hSA ha, ?_⟩
    intro h
    exact hn ⟨a, ha, h⟩
  have h := (Finset.card_le_card hsub).trans (card_sdiff_hammersleySinkEvolve_le_length A events)
  omega

/-- If more initial particles lie to the right of the isolated discrepancy
than there are events, the isolated discrepancy survives. -/
theorem hammersleySinkEvolve_isolated_survives_of_many_sources
    {α : Type} [LinearOrder α] (A S : Finset α) (hSA : S ⊆ A)
    (events : List (HammersleySinkEvent α)) (c : α) (hc : c ∉ A)
    (hcS : ∀ a ∈ S, c ≤ a) (hcard : events.length < S.card)
    (havoid : ∀ a ∈ S, a ∉ hammersleySinkUpdates events)
    (hf : HammersleySinkEventsFresh (insert c A) events) :
    ∃ c', c' ∉ hammersleySinkEvolve A events ∧
      hammersleySinkEvolve (insert c A) events = insert c' (hammersleySinkEvolve A events) := by
  obtain ⟨a, haS, ha⟩ := exists_surviving_hammersley_initial A S hSA events hcard
  exact hammersleySinkEvolve_isolated_survives_of_barrier A events a c hc (hcS a haS)
    hf (havoid a haS) ha

end ParetoPeeling
