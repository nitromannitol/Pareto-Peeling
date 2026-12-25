import ParetoPeeling.Steps.Sec3.HammersleyRankSurvival

/-! # Comparison along Hammersley evolutions

The eventwise order of a ranked discrepancy and an isolated discrepancy
extends along a finite chronological list of coupled events.
-/

namespace ParetoPeeling

/-- The lower evolution of a nonempty coupled event list begins with its
first event. -/
theorem hammersleyCoupled_lower_cons {α : Type} [LinearOrder α]
    (A : Finset α) (e : HammersleyCoupledEvent α) (es : List (HammersleyCoupledEvent α)) :
    hammersleySinkEvolve A ((e :: es).map HammersleyCoupledEvent.lower) =
      hammersleySinkEvolve (e.applyLower A) (es.map HammersleyCoupledEvent.lower) := by
  rfl

/-- The upper evolution of a nonempty coupled event list begins with its
first event. -/
theorem hammersleyCoupled_upper_cons {α : Type} [LinearOrder α]
    (B : Finset α) (e : HammersleyCoupledEvent α) (es : List (HammersleyCoupledEvent α)) :
    hammersleySinkEvolve B ((e :: es).filterMap HammersleyCoupledEvent.upper) =
      hammersleySinkEvolve (e.applyUpper B) (es.filterMap HammersleyCoupledEvent.upper) := by
  cases e <;> rfl

/-- Coupled event transitions preserve nesting. -/
theorem HammersleyCoupledEvent.apply_mono {α : Type} [LinearOrder α]
    (e : HammersleyCoupledEvent α) {A B : Finset α} (hAB : A ⊆ B) :
    e.applyLower A ⊆ e.applyUpper B := by
  cases e with
  | update x => exact hammersleyUpdate_mono hAB x
  | sharedSink => exact hammersleySink_mono hAB
  | lowerSink => exact (hammersleySink_subset A).trans hAB

/-- Freshness for a coupled upper evolution separates into its first event
and its remaining events. -/
theorem HammersleyCoupledEvent.freshUpper_cons {α : Type} [LinearOrder α]
    (e : HammersleyCoupledEvent α) (B : Finset α) (es : List (HammersleyCoupledEvent α))
    (hf : HammersleySinkEventsFresh B ((e :: es).filterMap HammersleyCoupledEvent.upper)) :
    (match e with | .update x => x ∉ B | _ => True) ∧
      HammersleySinkEventsFresh (e.applyUpper B) (es.filterMap HammersleyCoupledEvent.upper) := by
  cases e with
  | update x => exact hf
  | sharedSink => exact ⟨trivial, hf⟩
  | lowerSink => exact ⟨trivial, hf⟩

/-- Freshness for a coupled lower evolution separates into its first event
and its remaining events. -/
theorem HammersleyCoupledEvent.freshLower_cons {α : Type} [LinearOrder α]
    (e : HammersleyCoupledEvent α) (A : Finset α) (es : List (HammersleyCoupledEvent α))
    (hf : HammersleySinkEventsFresh A ((e :: es).map HammersleyCoupledEvent.lower)) :
    (match e with | .update x => x ∉ A | _ => True) ∧
      HammersleySinkEventsFresh (e.applyLower A) (es.map HammersleyCoupledEvent.lower) := by
  cases e with
  | update x => exact hf
  | sharedSink => exact ⟨trivial, hf⟩
  | lowerSink => exact ⟨trivial, hf⟩

/-- A finite coupled evolution preserves the order of a ranked discrepancy
and a surviving isolated discrepancy. -/
theorem hammersley_thinnedSink_rank_le_isolated {α : Type} [LinearOrder α]
    (events : List (HammersleyCoupledEvent α)) (A B : Finset α) (hAB : A ⊆ B)
    (c d c' d' : α) (k : ℕ) (hc : c ∉ A) (hd : d ∈ B \ A) (hdc : d ≤ c)
    (hrank : ((B \ A).filter (fun y => y ≤ d)).card = k)
    (hfB : HammersleySinkEventsFresh B (events.filterMap HammersleyCoupledEvent.upper))
    (hfC : HammersleySinkEventsFresh (insert c A) (events.map HammersleyCoupledEvent.lower))
    (hc' : c' ∉ hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower))
    (heq : hammersleySinkEvolve (insert c A) (events.map HammersleyCoupledEvent.lower) =
      insert c' (hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower)))
    (hd' : d' ∈ hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper) \
      hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower))
    (hrank' : (((hammersleySinkEvolve B (events.filterMap HammersleyCoupledEvent.upper)) \
      (hammersleySinkEvolve A (events.map HammersleyCoupledEvent.lower))).filter
      (fun y => y ≤ d')).card = k + hammersleyRemovedSinkCount events) : d' ≤ c' := by
  classical
  induction events generalizing A B c d k with
  | nil =>
    simp only [List.map_nil, List.filterMap_nil, hammersleySinkEvolve, List.foldl_nil,
      hammersleyRemovedSinkCount, Nat.add_zero] at hc' heq hd' hrank'
    have hcc : c = c' := by
      have hmem : c' ∈ insert c A := by rw [heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h.symm
      · exact (hc' h).elim
    have hdd : d = d' := Finset.eq_of_equal_leftRank (B \ A) hd hd' (hrank.trans hrank'.symm)
    simpa only [← hcc, ← hdd] using hdc
  | cons e es ih =>
    obtain ⟨hfBhead, hfBtail⟩ := e.freshUpper_cons B es hfB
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
    have hk : 0 < k := by
      rw [← hrank]
      exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, le_rfl⟩⟩
    let k₁ := k + hammersleyRemovedSinkCount [e]
    have hrank'' : (((hammersleySinkEvolve (e.applyUpper B) (es.filterMap HammersleyCoupledEvent.upper)) \
        (hammersleySinkEvolve (e.applyLower A) (es.map HammersleyCoupledEvent.lower))).filter
        (fun y => y ≤ d')).card = k₁ + hammersleyRemovedSinkCount es := by
      convert hrank' using 1
      cases e <;> simp [k₁, hammersleyRemovedSinkCount, Nat.add_assoc]
    have hk₁ : 0 < k₁ := by dsimp only [k₁]; omega
    obtain ⟨d₁, hd₁, hrank₁⟩ := hammersley_thinnedSink_exists_prior_rank
      (e.applyLower A) (e.applyUpper B) (e.apply_mono hAB) es hfBtail k₁ hk₁ d' hrank''
    have hxc : match e with | .update x => x ≠ c | _ => True := by
      cases e with
      | update x => exact fun h => hfChead (h ▸ Finset.mem_insert_self _ _)
      | sharedSink => trivial
      | lowerSink => trivial
    have hd₁c₁ : d₁ ≤ c₁ := by
      cases e <;> exact HammersleyCoupledEvent.rank_le_isolated _ A B hAB d c d₁ c₁ k
        hc hd hdc hrank hfBhead hxc hc₁ heq₁ hd₁ hrank₁
    rw [heq₁] at hfCtail heq
    exact ih (e.applyLower A) (e.applyUpper B) (e.apply_mono hAB) c₁ d₁ k₁
      hc₁ hd₁ hd₁c₁ hrank₁ hfBtail hfCtail hc' heq hd' hrank''

end ParetoPeeling
