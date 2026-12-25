import ParetoPeeling.Steps.Sec3.HammersleyRankUniqueness
import ParetoPeeling.Steps.Sec3.HammersleyThinnedSinks

/-! # Motion of a ranked discrepancy

Under shared fresh updates and thinned sinks, a discrepancy whose rank
increases by the number of removed sinks cannot move to the left.
-/

namespace ParetoPeeling

/-- The number of discrepancies on a ray is the difference of the nested
particle counts on that ray. -/
theorem Finset.card_filter_sdiff_eq_sub {α : Type*} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (r : α) :
    ((B \ A).filter (fun y => y ≤ r)).card =
      (B.filter (fun y => y ≤ r)).card - (A.filter (fun y => y ≤ r)).card := by
  classical
  have hset : (B \ A).filter (fun y => y ≤ r) =
      B.filter (fun y => y ≤ r) \ A.filter (fun y => y ≤ r) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hset, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hAB)]

/-- A point in a finite ordered set contributes strictly to its left rank. -/
theorem Finset.card_filter_lt_of_mem {α : Type*} [LinearOrder α]
    (D : Finset α) {x d : α} (hd : d ∈ D) (hxd : x < d) :
    (D.filter (fun y => y ≤ x)).card < (D.filter (fun y => y ≤ d)).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro y hy
    obtain ⟨hyD, hyx⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyD, hyx.trans hxd.le⟩
  · intro heq
    have hd' : d ∈ D.filter (fun y => y ≤ d) := Finset.mem_filter.mpr ⟨hd, le_rfl⟩
    rw [← heq] at hd'
    exact (not_le_of_gt hxd) (Finset.mem_filter.mp hd').2

/-- A ranked discrepancy cannot move left when its rank is incremented by
the number of sinks removed from the upper process. -/
theorem hammersley_thinnedSink_rank_monotone {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (events : List (HammersleyCoupledEvent α))
    (hfresh : HammersleySinkEventsFresh B (events.filterMap HammersleyCoupledEvent.upper))
    (d d' : α) (k : ℕ) (hd : d ∈ B \ A)
    (hrank : ((B \ A).filter (fun y => y ≤ d)).card = k)
    (hrank' : (((hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper)) \ 
        (hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower))).filter (fun y => y ≤ d')).card =
      k + hammersleyRemovedSinkCount events) : d ≤ d' := by
  classical
  by_contra h
  have hlt : d' < d := lt_of_not_ge h
  have hbefore := Finset.card_filter_lt_of_mem (B \ A) hd hlt
  rw [hrank] at hbefore
  have hafter : hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower) ⊆
      hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper) :=
    hammersley_thinnedSink_evolve_mono hAB events
  have hgap := hammersley_thinnedSink_card_filter_gap_le hAB events d' hfresh
  rw [← Finset.card_filter_sdiff_eq_sub _ _ hafter,
    ← Finset.card_filter_sdiff_eq_sub _ _ hAB, hrank'] at hgap
  omega

end ParetoPeeling
