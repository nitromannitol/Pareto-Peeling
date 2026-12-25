import ParetoPeeling.Steps.Sec3.HammersleySinkEvolution

/-! # A single Hammersley discrepancy

Coupled update-and-sink evolutions starting with at most one extra particle
retain at most one extra particle. The extra point is the finite
second-class discrepancy.
-/

namespace ParetoPeeling

/-- Nested finite configurations differing by at most one point either agree
or differ by exactly one inserted point. -/
theorem finset_eq_or_eq_insert_of_card_le {α : Type} [DecidableEq α]
    {A B : Finset α} (hAB : A ⊆ B) (hcard : B.card ≤ A.card + 1) :
    B = A ∨ ∃ x, x ∉ A ∧ B = insert x A := by
  let D := B \ A
  have hD : D.card ≤ 1 := by
    dsimp only [D]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
    omega
  by_cases hne : D.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    have hunique : ∀ y ∈ D, y = x := by
      intro y hy
      exact (Finset.card_le_one.mp hD) y hy x hx
    right
    refine ⟨x, hxA, ?_⟩
    ext y
    simp only [Finset.mem_insert]
    constructor
    · intro hy
      by_cases hyA : y ∈ A
      · exact Or.inr hyA
      · exact Or.inl (hunique y (Finset.mem_sdiff.mpr ⟨hy, hyA⟩))
    · rintro (rfl | hy)
      · exact hxB
      · exact hAB hy
  · left
    apply Finset.Subset.antisymm
    · intro x hxB
      by_contra hxA
      exact hne ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxA⟩⟩
    · exact hAB

/-- A shared fresh update keeps nested configurations within one particle
of each other. -/
theorem hammersleyUpdate_card_le_add_one {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (hcard : B.card ≤ A.card + 1)
    (x : α) (hx : x ∉ B) :
    (hammersleyUpdate A x).card ≤ (hammersleyUpdate B x).card ∧
      (hammersleyUpdate B x).card ≤ (hammersleyUpdate A x).card + 1 := by
  have hsub := hammersleyUpdate_mono hAB x
  have hle := Finset.card_le_card hsub
  have hgap := hammersleyUpdate_card_gap_le hAB x hx
  have hcard' := Finset.card_le_card hAB
  exact ⟨hle, by omega⟩

/-- A shared sink keeps nested configurations within one particle of each
other. -/
theorem hammersleySink_card_le_add_one {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (hcard : B.card ≤ A.card + 1) :
    (hammersleySink A).card ≤ (hammersleySink B).card ∧
      (hammersleySink B).card ≤ (hammersleySink A).card + 1 := by
  have hsub := hammersleySink_mono hAB
  have hle := Finset.card_le_card hsub
  have ha := card_hammersleySink_add A
  have hb := card_hammersleySink_add B
  have hcard' := Finset.card_le_card hAB
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    simp only [hA, hB, if_true] at ha hb
    exact ⟨hle, by omega⟩
  · by_cases hB : B.Nonempty
    · simp only [hA, hB, if_false, if_true] at ha hb
      exact ⟨hle, by omega⟩
    · simp only [hA, hB, if_false] at ha hb
      exact ⟨hle, by omega⟩

/-- Fresh coupled update-and-sink evolutions preserve a gap of at most one
particle. -/
theorem hammersleySinkEvolve_card_le_add_one {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (hcard : B.card ≤ A.card + 1)
    (events : List (HammersleySinkEvent α)) (hfresh : HammersleySinkEventsFresh B events) :
    hammersleySinkEvolve A events ⊆ hammersleySinkEvolve B events ∧
      (hammersleySinkEvolve B events).card ≤ (hammersleySinkEvolve A events).card + 1 := by
  induction events generalizing A B with
  | nil => exact ⟨hAB, hcard⟩
  | cons e es ih =>
    cases e with
    | update x =>
      have h := hammersleyUpdate_card_le_add_one hAB hcard x hfresh.1
      exact ih (hammersleyUpdate_mono hAB x) h.2 hfresh.2
    | sink =>
      have h := hammersleySink_card_le_add_one hAB hcard
      exact ih (hammersleySink_mono hAB) h.2 hfresh

/-- After any fresh coupled evolution, the initial single discrepancy has
coalesced or remains a unique extra particle. -/
theorem hammersleySinkEvolve_single_discrepancy {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (hcard : B.card ≤ A.card + 1)
    (events : List (HammersleySinkEvent α)) (hfresh : HammersleySinkEventsFresh B events) :
    hammersleySinkEvolve B events = hammersleySinkEvolve A events ∨
      ∃ x, x ∉ hammersleySinkEvolve A events ∧
        hammersleySinkEvolve B events = insert x (hammersleySinkEvolve A events) := by
  have h := hammersleySinkEvolve_card_le_add_one hAB hcard events hfresh
  exact finset_eq_or_eq_insert_of_card_le h.1 h.2

end ParetoPeeling
