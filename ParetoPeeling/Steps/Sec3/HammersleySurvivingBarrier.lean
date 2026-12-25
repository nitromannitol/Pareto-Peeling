import ParetoPeeling.Steps.Sec3.HammersleyRankBirth

/-! # A surviving particle bounds an isolated discrepancy

A particle present throughout a fresh finite evolution is a barrier to an
isolated discrepancy initially on its left.
-/

namespace ParetoPeeling

/-- Freshness passes to a nested initial configuration. -/
theorem HammersleySinkEventsFresh.of_subset {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (events : List (HammersleySinkEvent α))
    (hf : HammersleySinkEventsFresh B events) : HammersleySinkEventsFresh A events := by
  induction events generalizing A B with
  | nil => trivial
  | cons e es ih =>
    cases e with
    | update x => exact ⟨fun hx => hf.1 (hAB hx), ih (hammersleyUpdate_mono hAB x) hf.2⟩
    | sink => exact ih (hammersleySink_mono hAB) hf

/-- Every particle in a finite evolution comes from the initial configuration
or from an update location. -/
theorem hammersleySinkEvolve_mem_initial_or_update {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (a : α)
    (ha : a ∈ hammersleySinkEvolve A events) : a ∈ A ∨ a ∈ hammersleySinkUpdates events := by
  induction events generalizing A with
  | nil => exact Or.inl ha
  | cons e es ih =>
    cases e with
    | update x =>
      have h := ih (hammersleyUpdate A x) ha
      rcases h with h | h
      · rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert A x h) with he | he
        · exact Or.inr (by simp [hammersleySinkUpdates, he])
        · exact Or.inl he
      · exact Or.inr (by simp [hammersleySinkUpdates, h])
    | sink =>
      have h := ih (hammersleySink A) ha
      rcases h with h | h
      · exact Or.inl (hammersleySink_subset A h)
      · exact Or.inr h

/-- The rank of an initial particle that survives all events decreases by
exactly the number of sinks. -/
theorem hammersleySinkEvolve_survivor_rank {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (a : α)
    (hf : HammersleySinkEventsFresh A events)
    (havoid : a ∉ hammersleySinkUpdates events)
    (ha : a ∈ hammersleySinkEvolve A events) :
    ((hammersleySinkEvolve A events).filter (fun y => y ≤ a)).card +
      hammersleySinkCount events = (A.filter (fun y => y ≤ a)).card := by
  induction events generalizing A with
  | nil => simp only [hammersleySinkEvolve, List.foldl_nil, hammersleySinkCount, Nat.add_zero]
  | cons e es ih =>
    cases e with
    | update x =>
      have hav : a ∉ hammersleySinkUpdates es := by
        intro h; exact havoid (by simp [hammersleySinkUpdates, h])
      have hax : a ≠ x := by
        intro h; exact havoid (by simp [hammersleySinkUpdates, h])
      have hast : a ∈ hammersleyUpdate A x :=
        (hammersleySinkEvolve_mem_initial_or_update _ es a ha).resolve_right hav
      have haA : a ∈ A := by
        rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert A x hast) with h | h
        · exact (hax h).elim
        · exact h
      have hstep := hammersleyUpdate_filter_le_existing A x a hf.1 haA
      have hrest := ih (hammersleyUpdate A x) hf.2 hav ha
      simp only [hammersleySinkEvolve, List.foldl_cons, HammersleySinkEvent.apply,
        hammersleySinkCount] at hrest ⊢
      rw [hstep] at hrest
      exact hrest
    | sink =>
      have hast : a ∈ hammersleySink A :=
        (hammersleySinkEvolve_mem_initial_or_update _ es a ha).resolve_right havoid
      have haA : a ∈ A := hammersleySink_subset A hast
      have hstep := card_hammersleySink_filter_le_add A a
      rw [if_pos ⟨a, haA, le_rfl⟩] at hstep
      have hrest := ih (hammersleySink A) hf havoid ha
      simp only [hammersleySinkEvolve, List.foldl_cons, HammersleySinkEvent.apply,
        hammersleySinkCount] at hrest ⊢
      omega

/-- An initial particle that survives without being an update location prevents
the isolated discrepancy to its left from coalescing. -/
theorem hammersleySinkEvolve_isolated_survives_of_barrier {α : Type} [LinearOrder α]
    (A : Finset α) (events : List (HammersleySinkEvent α)) (a c : α)
    (hc : c ∉ A) (hca : c ≤ a)
    (hf : HammersleySinkEventsFresh (insert c A) events)
    (havoid : a ∉ hammersleySinkUpdates events)
    (ha : a ∈ hammersleySinkEvolve A events) :
    ∃ c', c' ∉ hammersleySinkEvolve A events ∧
      hammersleySinkEvolve (insert c A) events = insert c' (hammersleySinkEvolve A events) := by
  classical
  have hsub : A ⊆ insert c A := Finset.subset_insert _ _
  have hfA := hf.of_subset hsub events
  have haC : a ∈ hammersleySinkEvolve (insert c A) events :=
    hammersleySinkEvolve_mono hsub events ha
  have hA := hammersleySinkEvolve_survivor_rank A events a hfA havoid ha
  have hC := hammersleySinkEvolve_survivor_rank (insert c A) events a hf havoid haC
  have hinit : ((insert c A).filter (fun y => y ≤ a)).card =
      (A.filter (fun y => y ≤ a)).card + 1 := by
    rw [Finset.filter_insert, if_pos hca, Finset.card_insert_of_notMem]
    intro h
    exact hc (Finset.mem_filter.mp h).1
  have hneq : hammersleySinkEvolve (insert c A) events ≠ hammersleySinkEvolve A events := by
    intro heq
    rw [heq, hinit] at hC
    omega
  exact (hammersleySinkEvolve_single_discrepancy hsub (Finset.card_insert_le _ _) events hf).resolve_left hneq

end ParetoPeeling
