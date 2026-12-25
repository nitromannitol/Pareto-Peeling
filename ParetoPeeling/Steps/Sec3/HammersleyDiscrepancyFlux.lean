import ParetoPeeling.Steps.Sec3.HammersleySecondClassOrder

/-! # Counts of coupled Hammersley discrepancies

For nested configurations evolving under shared updates and sinks, the
number of extra particles in any left ray cannot increase.
-/

namespace ParetoPeeling

/-- A shared sink cannot increase the particle-count gap. -/
theorem hammersleySink_card_gap_le {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) :
    (hammersleySink B).card - (hammersleySink A).card ≤ B.card - A.card := by
  have hcard := Finset.card_le_card hAB
  have ha := card_hammersleySink_add A
  have hb := card_hammersleySink_add B
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    simp only [hA, hB, if_true] at ha hb
    omega
  · by_cases hB : B.Nonempty
    · simp only [hA, hB, if_false, if_true] at ha hb
      omega
    · simp only [hA, hB, if_false] at ha hb
      omega

/-- A shared event cannot increase the number of extra particles in any
left ray, provided an update location is fresh for the larger configuration. -/
theorem HammersleySinkEvent.card_filter_gap_le {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (e : HammersleySinkEvent α) (r : α)
    (hfresh : match e with | .update x => x ∉ B | .sink => True) :
    ((e.apply B).filter (fun y => y ≤ r)).card -
      ((e.apply A).filter (fun y => y ≤ r)).card ≤
      (B.filter (fun y => y ≤ r)).card - (A.filter (fun y => y ≤ r)).card := by
  classical
  have hsub : A.filter (fun y => y ≤ r) ⊆ B.filter (fun y => y ≤ r) :=
    Finset.filter_subset_filter _ hAB
  cases e with
  | update x =>
    change ((hammersleyUpdate B x).filter (fun y => y ≤ r)).card -
      ((hammersleyUpdate A x).filter (fun y => y ≤ r)).card ≤ _
    rw [hammersleyUpdate_filter_le, hammersleyUpdate_filter_le]
    by_cases hx : x ≤ r
    · rw [if_pos hx, if_pos hx]
      apply hammersleyUpdate_card_gap_le hsub
      exact fun hm => hfresh (Finset.mem_filter.mp hm).1
    · simp only [if_neg hx, le_refl]
  | sink =>
    change ((hammersleySink B).filter (fun y => y ≤ r)).card -
      ((hammersleySink A).filter (fun y => y ≤ r)).card ≤ _
    rw [hammersleySink_filter_le, hammersleySink_filter_le]
    exact hammersleySink_card_gap_le hsub

/-- The number of extra particles in any left ray cannot increase during a
fresh shared evolution. -/
theorem hammersleySinkEvolve_card_filter_gap_le {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (events : List (HammersleySinkEvent α)) (r : α)
    (hfresh : HammersleySinkEventsFresh B events) :
    ((hammersleySinkEvolve B events).filter (fun y => y ≤ r)).card -
      ((hammersleySinkEvolve A events).filter (fun y => y ≤ r)).card ≤
      (B.filter (fun y => y ≤ r)).card - (A.filter (fun y => y ≤ r)).card := by
  induction events generalizing A B with
  | nil => exact le_rfl
  | cons e es ih =>
    cases e with
    | update x =>
      have hstep := HammersleySinkEvent.card_filter_gap_le hAB (.update x) r hfresh.1
      exact (ih (hammersleyUpdate_mono hAB x) hfresh.2).trans hstep
    | sink =>
      have hstep := HammersleySinkEvent.card_filter_gap_le hAB .sink r trivial
      exact (ih (hammersleySink_mono hAB) hfresh).trans hstep

/-- Conservation for two evolutions expresses the change in their particle
count difference through the difference in update arrivals and sink losses. -/
theorem hammersleySinkEvolve_coupled_conservation {α : Type} [LinearOrder α]
    (A B : Finset α) (eventsA eventsB : List (HammersleySinkEvent α)) (r : α)
    (hfreshA : HammersleySinkEventsFresh A eventsA)
    (hfreshB : HammersleySinkEventsFresh B eventsB) :
    ((hammersleySinkEvolve B eventsB).filter (fun y => y ≤ r)).card +
      hammersleySinkLoss B eventsB r + hammersleySinkEventFlux A eventsA r +
      (A.filter (fun y => y ≤ r)).card =
    ((hammersleySinkEvolve A eventsA).filter (fun y => y ≤ r)).card +
      hammersleySinkLoss A eventsA r + hammersleySinkEventFlux B eventsB r +
      (B.filter (fun y => y ≤ r)).card := by
  have ha := card_hammersleySinkEvolve_filter_le_add_loss A eventsA r hfreshA
  have hb := card_hammersleySinkEvolve_filter_le_add_loss B eventsB r hfreshB
  omega

end ParetoPeeling
