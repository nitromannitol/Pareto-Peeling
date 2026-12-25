import ParetoPeeling.Steps.Sec3.HammersleyDiscrepancyFlux

/-! # Coupling with thinned sinks

Two Hammersley evolutions with shared updates and with some sinks removed
from the larger configuration remain ordered. The number of discrepancies
can increase by at most one at each removed sink.
-/

namespace ParetoPeeling

/-- Coupled updates, shared sinks, and sinks present only in the lower process. -/
inductive HammersleyCoupledEvent (α : Type)
  | update (x : α)
  | sharedSink
  | lowerSink

/-- Events seen by the process with all sinks. -/
def HammersleyCoupledEvent.lower {α : Type} : HammersleyCoupledEvent α → HammersleySinkEvent α
  | .update x => .update x
  | .sharedSink => .sink
  | .lowerSink => .sink

/-- Events seen by the process with thinned sinks. -/
def HammersleyCoupledEvent.upper {α : Type} : HammersleyCoupledEvent α → Option (HammersleySinkEvent α)
  | .update x => some (.update x)
  | .sharedSink => some .sink
  | .lowerSink => none

/-- The number of sinks removed from the upper process. -/
def hammersleyRemovedSinkCount {α : Type} : List (HammersleyCoupledEvent α) → ℕ
  | [] => 0
  | .lowerSink :: es => 1 + hammersleyRemovedSinkCount es
  | _ :: es => hammersleyRemovedSinkCount es

/-- Shared updates and thinning sinks preserve inclusion of the coupled
particle configurations. -/
theorem hammersley_thinnedSink_evolve_mono {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (events : List (HammersleyCoupledEvent α)) :
    hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower) ⊆
      hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper) := by
  induction events generalizing A B with
  | nil => exact hAB
  | cons e es ih =>
    cases e with
    | update x => exact ih (hammersleyUpdate_mono hAB x)
    | sharedSink => exact ih (hammersleySink_mono hAB)
    | lowerSink => exact ih ((hammersleySink_subset A).trans hAB)

/-- Each removed sink creates at most one additional discrepancy. -/
theorem hammersley_thinnedSink_card_gap_le {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (events : List (HammersleyCoupledEvent α))
    (hfresh : HammersleySinkEventsFresh B (events.filterMap HammersleyCoupledEvent.upper)) :
    (hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper)).card -
      (hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower)).card ≤
    B.card - A.card + hammersleyRemovedSinkCount events := by
  induction events generalizing A B with
  | nil => simp [hammersleySinkEvolve, hammersleyRemovedSinkCount]
  | cons e es ih =>
    cases e with
    | update x =>
      have hf : x ∉ B ∧ HammersleySinkEventsFresh (hammersleyUpdate B x)
          (es.filterMap HammersleyCoupledEvent.upper) := hfresh
      have hg := hammersleyUpdate_card_gap_le hAB x hf.1
      have h := ih (hammersleyUpdate_mono hAB x) hf.2
      simpa only [List.map_cons, List.filterMap_cons, HammersleyCoupledEvent.lower,
        HammersleyCoupledEvent.upper, Option.some.injEq, List.cons.injEq,
        hammersleySinkEvolve, List.foldl_cons, HammersleySinkEvent.apply,
        hammersleyRemovedSinkCount] using (h.trans (Nat.add_le_add_right hg _))
    | sharedSink =>
      have h := ih (hammersleySink_mono hAB) hfresh
      have hg := hammersleySink_card_gap_le hAB
      simpa only [List.map_cons, List.filterMap_cons, HammersleyCoupledEvent.lower,
        HammersleyCoupledEvent.upper, hammersleySinkEvolve, List.foldl_cons,
        HammersleySinkEvent.apply, hammersleyRemovedSinkCount] using
          (h.trans (Nat.add_le_add_right hg _))
    | lowerSink =>
      have hsub : hammersleySink A ⊆ B := (hammersleySink_subset A).trans hAB
      have h := ih hsub hfresh
      have hs := card_hammersleySink_add A
      have hc := Finset.card_le_card hAB
      have hg : B.card - (hammersleySink A).card ≤ B.card - A.card + 1 := by
        split_ifs at hs <;> omega
      simp only [List.map_cons, List.filterMap_cons, HammersleyCoupledEvent.lower,
        HammersleyCoupledEvent.upper, hammersleySinkEvolve, List.foldl_cons,
        HammersleySinkEvent.apply, hammersleyRemovedSinkCount] at h ⊢
      omega

/-- In every left ray, the discrepancy count increases by at most the
number of removed sinks. -/
theorem hammersley_thinnedSink_card_filter_gap_le {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (events : List (HammersleyCoupledEvent α))
    (r : α)
    (hfresh : HammersleySinkEventsFresh B (events.filterMap HammersleyCoupledEvent.upper)) :
    ((hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper)).filter
      (fun y => y ≤ r)).card -
      ((hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower)).filter
        (fun y => y ≤ r)).card ≤
    (B.filter (fun y => y ≤ r)).card - (A.filter (fun y => y ≤ r)).card +
      hammersleyRemovedSinkCount events := by
  induction events generalizing A B with
  | nil => simp [hammersleySinkEvolve, hammersleyRemovedSinkCount]
  | cons e es ih =>
    cases e with
    | update x =>
      have hf : x ∉ B ∧ HammersleySinkEventsFresh (hammersleyUpdate B x)
          (es.filterMap HammersleyCoupledEvent.upper) := hfresh
      have hg := HammersleySinkEvent.card_filter_gap_le hAB (.update x) r hf.1
      have h := ih (hammersleyUpdate_mono hAB x) hf.2
      simpa only [List.map_cons, List.filterMap_cons, HammersleyCoupledEvent.lower,
        HammersleyCoupledEvent.upper, hammersleySinkEvolve, List.foldl_cons,
        HammersleySinkEvent.apply, hammersleyRemovedSinkCount] using
          (h.trans (Nat.add_le_add_right hg _))
    | sharedSink =>
      have h := ih (hammersleySink_mono hAB) hfresh
      have hg := HammersleySinkEvent.card_filter_gap_le hAB .sink r trivial
      simpa only [List.map_cons, List.filterMap_cons, HammersleyCoupledEvent.lower,
        HammersleyCoupledEvent.upper, hammersleySinkEvolve, List.foldl_cons,
        HammersleySinkEvent.apply, hammersleyRemovedSinkCount] using
          (h.trans (Nat.add_le_add_right hg _))
    | lowerSink =>
      have hsub : hammersleySink A ⊆ B := (hammersleySink_subset A).trans hAB
      have h := ih hsub hfresh
      have hs := card_hammersleySink_filter_le_add A r
      have hc := Finset.card_le_card (Finset.filter_subset_filter (fun y => y ≤ r) hAB)
      have hg : (B.filter (fun y => y ≤ r)).card -
          ((hammersleySink A).filter (fun y => y ≤ r)).card ≤
          (B.filter (fun y => y ≤ r)).card - (A.filter (fun y => y ≤ r)).card + 1 := by
        split_ifs at hs <;> omega
      simp only [List.map_cons, List.filterMap_cons, HammersleyCoupledEvent.lower,
        HammersleyCoupledEvent.upper, hammersleySinkEvolve, List.foldl_cons,
        HammersleySinkEvent.apply, hammersleyRemovedSinkCount] at h ⊢
      omega

end ParetoPeeling
