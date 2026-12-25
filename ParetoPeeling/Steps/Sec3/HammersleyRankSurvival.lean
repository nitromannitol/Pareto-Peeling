import ParetoPeeling.Steps.Sec3.HammersleyRankEventComparison
import ParetoPeeling.Steps.Sec3.HammersleyDiscrepancyIdentity

/-! # Survival of discrepancy ranks

A discrepancy at the final rank forces the corresponding earlier rank to
exist, even though discrepancies may coalesce during a finite evolution.
-/

namespace ParetoPeeling

/-- A final discrepancy of rank `k` plus the number of removed sinks implies
that rank `k` was already present before the evolution. -/
theorem hammersley_thinnedSink_exists_prior_rank {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (events : List (HammersleyCoupledEvent α))
    (hfresh : HammersleySinkEventsFresh B (events.filterMap HammersleyCoupledEvent.upper))
    (k : ℕ) (hk : 0 < k) (d : α)
    (hrank : (((hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper)) \
        (hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower))).filter
        (fun y => y ≤ d)).card = k + hammersleyRemovedSinkCount events) :
    ∃ x ∈ B \ A, ((B \ A).filter (fun y => y ≤ x)).card = k := by
  classical
  let A' := hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower)
  let B' := hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper)
  have hsub : A' ⊆ B' := hammersley_thinnedSink_evolve_mono hAB events
  have hfinal : k + hammersleyRemovedSinkCount events ≤ B'.card - A'.card := by
    rw [← Finset.card_sdiff_of_subset hsub, ← hrank]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hgap : B'.card - A'.card ≤ B.card - A.card + hammersleyRemovedSinkCount events :=
    hammersley_thinnedSink_card_gap_le hAB events hfresh
  have hkcard : k ≤ (B \ A).card := by
    rw [Finset.card_sdiff_of_subset hAB]
    omega
  exact exists_point_of_finset_rank (B \ A) k hk hkcard

/-- A single coupled event either coalesces an isolated discrepancy or
leaves a unique isolated discrepancy. -/
theorem HammersleyCoupledEvent.single_discrepancy {α : Type} [LinearOrder α]
    (e : HammersleyCoupledEvent α) (A : Finset α) (c : α)
    (hfresh : match e with | .update x => x ∉ insert c A | _ => True) :
    e.applyLower (insert c A) = e.applyLower A ∨
      ∃ c', c' ∉ e.applyLower A ∧ e.applyLower (insert c A) = insert c' (e.applyLower A) := by
  have hsub : A ⊆ insert c A := Finset.subset_insert _ _
  have hcard : (insert c A).card ≤ A.card + 1 := Finset.card_insert_le _ _
  have hf : HammersleySinkEventsFresh (insert c A) [e.lower] := by
    cases e with
    | update x => exact ⟨hfresh, trivial⟩
    | sharedSink => trivial
    | lowerSink => trivial
  have h := hammersleySinkEvolve_single_discrepancy hsub hcard [e.lower] hf
  simpa only [hammersleySinkEvolve, List.foldl_cons, List.foldl_nil,
    HammersleyCoupledEvent.applyLower] using h

end ParetoPeeling
