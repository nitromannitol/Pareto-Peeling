import ParetoPeeling.Steps.Sec3.HammersleyRankEvolutionComparison

/-! # Birth of a ranked discrepancy

The first sink omitted from the upper process creates a discrepancy to the
left of a surviving isolated discrepancy.
-/

namespace ParetoPeeling

/-- After an omitted sink, every first-ranked discrepancy is to the left of
a surviving isolated discrepancy. -/
theorem hammersleyRemovedSink_firstRank_le_isolated {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (c c' d : α) (hc : c ∉ A)
    (hc' : c' ∉ hammersleySink A)
    (heq : hammersleySink (insert c A) = insert c' (hammersleySink A))
    (hd : d ∈ B \ hammersleySink A)
    (hrank : ((B \ hammersleySink A).filter (fun y => y ≤ d)).card = 1) : d ≤ c' := by
  classical
  obtain ⟨_, hcount⟩ := hammersleySink_isolated_filter_count A c c' hc hc' heq
  have hpos : 0 < (A.filter (fun y => y ≤ c')).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have haA := (Finset.mem_filter.mp ha).1
  have hac := (Finset.mem_filter.mp ha).2
  have hA : A.Nonempty := ⟨a, haA⟩
  let m := A.min' hA
  have hmA : m ∈ A := Finset.min'_mem A hA
  have hmc : m ≤ c' := (Finset.min'_le A a haA).trans hac
  have hm : m ∈ B \ hammersleySink A := by
    apply Finset.mem_sdiff.mpr
    constructor
    · exact hAB hmA
    · change m ∉ if h : A.Nonempty then A.erase (A.min' h) else A
      rw [dif_pos hA]
      exact Finset.notMem_erase _ _
  by_contra hn
  have hmd : m < d := hmc.trans_lt (lt_of_not_ge hn)
  have hpositive : 0 < ((B \ hammersleySink A).filter (fun y => y ≤ m)).card :=
    Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, le_rfl⟩⟩
  have hlt := Finset.card_filter_lt_of_mem (B \ hammersleySink A) hd hmd
  rw [hrank] at hlt
  omega

/-- The discrepancy whose rank equals the number of omitted sinks cannot
pass a surviving isolated discrepancy, including at the first omitted sink. -/
theorem hammersley_thinnedSink_removedRank_le_isolated {α : Type} [LinearOrder α]
    (events : List (HammersleyCoupledEvent α)) (A B : Finset α) (hAB : A ⊆ B)
    (c c' d' : α) (hc : c ∉ A)
    (hfB : HammersleySinkEventsFresh B (events.filterMap HammersleyCoupledEvent.upper))
    (hfC : HammersleySinkEventsFresh (insert c A) (events.map HammersleyCoupledEvent.lower))
    (hc' : c' ∉ hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower))
    (heq : hammersleySinkEvolve (insert c A) (events.map HammersleyCoupledEvent.lower) =
      insert c' (hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower)))
    (hd' : d' ∈ hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper) \
      hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower))
    (hrank' : (((hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper)) \
      (hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower))).filter
      (fun y => y ≤ d')).card = hammersleyRemovedSinkCount events) : d' ≤ c' := by
  classical
  induction events generalizing A B c with
  | nil =>
    simp only [List.map_nil, List.filterMap_nil, hammersleySinkEvolve, List.foldl_nil,
      hammersleyRemovedSinkCount] at hd' hrank'
    have hp : 0 < ((B \ A).filter (fun y => y ≤ d')).card :=
      Finset.card_pos.mpr ⟨d', Finset.mem_filter.mpr ⟨hd', le_rfl⟩⟩
    omega
  | cons e es ih =>
    obtain ⟨_, hfBtail⟩ := e.freshUpper_cons B es hfB
    obtain ⟨hfChead, hfCtail⟩ := e.freshLower_cons (insert c A) es hfC
    rw [hammersleyCoupled_lower_cons] at hc' heq
    rw [hammersleyCoupled_upper_cons, hammersleyCoupled_lower_cons] at hd' hrank'
    have hneq : e.applyLower (insert c A) ≠ e.applyLower A := by
      intro he
      rw [he] at heq
      apply hc'
      rw [heq]
      exact Finset.mem_insert_self _ _
    have hsingle : e.applyLower (insert c A) = e.applyLower A ∨
        ∃ c₁, c₁ ∉ e.applyLower A ∧ e.applyLower (insert c A) = insert c₁ (e.applyLower A) := by
      cases e <;> exact HammersleyCoupledEvent.single_discrepancy _ A c hfChead
    obtain ⟨c₁, hc₁, heq₁⟩ := hsingle.resolve_left hneq
    rw [heq₁] at hfCtail heq
    cases e with
    | update x =>
      apply ih (hammersleyUpdate A x) (hammersleyUpdate B x) (hammersleyUpdate_mono hAB x)
        c₁ hc₁ hfBtail hfCtail hc' heq hd'
      simpa only [hammersleyRemovedSinkCount, HammersleyCoupledEvent.applyUpper,
        HammersleyCoupledEvent.applyLower, HammersleyCoupledEvent.lower,
        HammersleySinkEvent.apply] using hrank'
    | sharedSink =>
      apply ih (hammersleySink A) (hammersleySink B) (hammersleySink_mono hAB)
        c₁ hc₁ hfBtail hfCtail hc' heq hd'
      simpa only [hammersleyRemovedSinkCount, HammersleyCoupledEvent.applyUpper,
        HammersleyCoupledEvent.applyLower, HammersleyCoupledEvent.lower,
        HammersleySinkEvent.apply] using hrank'
    | lowerSink =>
      have hsub : hammersleySink A ⊆ B := (hammersleySink_subset A).trans hAB
      have hrank'' : (((hammersleySinkEvolve B (es.filterMap HammersleyCoupledEvent.upper)) \
          (hammersleySinkEvolve (hammersleySink A) (es.map HammersleyCoupledEvent.lower))).filter
          (fun y => y ≤ d')).card = 1 + hammersleyRemovedSinkCount es := by
        simpa only [HammersleyCoupledEvent.applyUpper, HammersleyCoupledEvent.applyLower,
          HammersleyCoupledEvent.lower, HammersleySinkEvent.apply,
          hammersleyRemovedSinkCount] using hrank'
      obtain ⟨d₁, hd₁, hrank₁⟩ := hammersley_thinnedSink_exists_prior_rank
        (hammersleySink A) B hsub es hfBtail 1 (by omega) d' hrank''
      have hd₁c₁ : d₁ ≤ c₁ :=
        hammersleyRemovedSink_firstRank_le_isolated A B hAB c c₁ d₁ hc hc₁ heq₁ hd₁ hrank₁
      exact hammersley_thinnedSink_rank_le_isolated es (hammersleySink A) B hsub c₁ d₁ c' d' 1
        hc₁ hd₁ hd₁c₁ hrank₁ hfBtail hfCtail hc' heq hd' hrank''

end ParetoPeeling
