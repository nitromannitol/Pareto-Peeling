import ParetoPeeling.Steps.Sec3.HammersleyRankMotion

/-! # Time prefixes of coupled Hammersley clouds

Chronological event lists at earlier times are prefixes of those at later
times for the same marked planar cloud.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- In a strictly time-ordered list, filtering by an upper time bound
returns the initial segment before the first later time. -/
theorem filter_time_eq_takeWhile (xs : List (ℝ × ℝ)) (T : ℝ)
    (h : xs.Pairwise (fun p q => p.1 < q.1)) :
    xs.filter (fun p => decide (p.1 ≤ T)) = xs.takeWhile (fun p => decide (p.1 ≤ T)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have hp := List.pairwise_cons.mp h
    rw [List.filter_cons, List.takeWhile_cons]
    by_cases hT : p.1 ≤ T
    · simp only [hT, decide_true, ↓reduceIte]
      exact congrArg (List.cons p) (ih hp.2)
    · simp only [hT, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      simp only [decide_eq_true_eq]
      exact not_le.mpr ((lt_of_not_ge hT).trans (hp.1 q hq))

/-- If one time-ordered cloud is obtained by discarding events after `T`,
its ordered finite-cutoff list is a prefix of the larger cloud's list. -/
theorem hammersleyOrderedUpdates_time_prefix
    (E₁ E₂ : Set (ℝ × ℝ)) (hE₁ : HammersleyUpdatesLeftFinite E₁)
    (hE₂ : HammersleyUpdatesLeftFinite E₂)
    (ht₁ : ∀ p ∈ E₁, ∀ q ∈ E₁, p.1 = q.1 → p = q)
    (ht₂ : ∀ p ∈ E₂, ∀ q ∈ E₂, p.1 = q.1 → p = q)
    (T L : ℝ) (hcloud : ∀ p, p ∈ E₁ ↔ p ∈ E₂ ∧ p.1 ≤ T) :
    hammersleyOrderedUpdates E₁ hE₁ ht₁ L <+: hammersleyOrderedUpdates E₂ hE₂ ht₂ L := by
  classical
  let rel (p q : ℝ × ℝ) : Prop := p.1 < q.1
  letI : Std.Irrefl rel := ⟨fun p => lt_irrefl p.1⟩
  have hfilter : (hammersleyOrderedUpdates E₂ hE₂ ht₂ L).filter (fun p => decide (p.1 ≤ T)) =
      hammersleyOrderedUpdates E₁ hE₁ ht₁ L := by
    apply List.Pairwise.eq_of_mem_iff (r := rel)
    · exact (pairwise_hammersleyOrderedUpdates E₂ hE₂ ht₂ L).sublist List.filter_sublist
    · exact pairwise_hammersleyOrderedUpdates E₁ hE₁ ht₁ L
    · intro p
      simp only [List.mem_filter, decide_eq_true_eq, mem_hammersleyOrderedUpdates, hcloud]
      tauto
  rw [filter_time_eq_takeWhile _ T (pairwise_hammersleyOrderedUpdates E₂ hE₂ ht₂ L)] at hfilter
  rw [← hfilter]
  exact List.takeWhile_prefix _

/-- The earlier common event cloud is the later cloud restricted by time. -/
theorem hammersleyCoupledPoissonEvents_time_restrict (Z : Set Plane) (T₁ T₂ γ δ : ℝ)
    (hT : T₁ ≤ T₂) (p : ℝ × ℝ) :
    p ∈ hammersleyCoupledPoissonEvents Z T₁ γ δ ↔
      p ∈ hammersleyCoupledPoissonEvents Z T₂ γ δ ∧ p.1 ≤ T₁ := by
  simp only [hammersleyCoupledPoissonEvents, Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨z, ⟨hz, ht0, ht1, hzγ⟩, rfl⟩
    exact ⟨⟨z, ⟨hz, ht0, ht1.trans hT, hzγ⟩, rfl⟩, ht1⟩
  · rintro ⟨⟨z, ⟨hz, ht0, _, hzγ⟩, rfl⟩, ht1⟩
    exact ⟨z, ⟨hz, ht0, ht1, hzγ⟩, rfl⟩

/-- The coupled event list at an earlier time is a prefix of the list at a
later time, at the same spatial cutoff. -/
theorem hammersleyCoupledCloudEvents_time_prefix (Z : Set Plane) (T₁ T₂ γ δ L : ℝ) (hT : T₁ ≤ T₂)
    (hE₁ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T₁ γ δ))
    (hE₂ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T₂ γ δ))
    (ht₁ : ∀ p ∈ hammersleyCoupledPoissonEvents Z T₁ γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T₁ γ δ, p.1 = q.1 → p = q)
    (ht₂ : ∀ p ∈ hammersleyCoupledPoissonEvents Z T₂ γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T₂ γ δ, p.1 = q.1 → p = q) :
    hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ L <+:
      hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ L := by
  exact (hammersleyOrderedUpdates_time_prefix _ _ hE₁ hE₂ ht₁ ht₂ T₁ L
    (hammersleyCoupledPoissonEvents_time_restrict Z T₁ T₂ γ δ hT)).map
      (fun p => hammersleyCoupledEventOfMark p.2)

/-- The number of removed sinks is additive under concatenation. -/
theorem hammersleyRemovedSinkCount_append {α : Type} (xs ys : List (HammersleyCoupledEvent α)) :
    hammersleyRemovedSinkCount (xs ++ ys) = hammersleyRemovedSinkCount xs + hammersleyRemovedSinkCount ys := by
  induction xs with
  | nil => simp [hammersleyRemovedSinkCount]
  | cons x xs ih =>
    cases x <;> simp [hammersleyRemovedSinkCount, ih, Nat.add_assoc]

/-- Freshness of a whole list implies freshness of its suffix after the
prefix has evolved. -/
theorem HammersleySinkEventsFresh.suffix {α : Type} [LinearOrder α]
    (A : Finset α) (xs ys : List (HammersleySinkEvent α))
    (h : HammersleySinkEventsFresh A (xs ++ ys)) :
    HammersleySinkEventsFresh (hammersleySinkEvolve A xs) ys := by
  induction xs generalizing A with
  | nil => exact h
  | cons e es ih =>
    cases e with
    | update x =>
      have htail : HammersleySinkEventsFresh (hammersleyUpdate A x) (es ++ ys) := h.2
      exact ih _ htail
    | sink => exact ih _ h

/-- At a common cutoff, ranked discrepancies at two times are ordered when
the later upper evolution has fresh updates. -/
theorem hammersleyCoupledCloud_rank_time_monotone
    (Z : Set Plane) (T₁ T₂ γ δ R : ℝ) (hT : T₁ ≤ T₂)
    (A B : Set ℝ) (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B) (hAB : A ⊆ B)
    (hE₁ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T₁ γ δ))
    (hE₂ : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T₂ γ δ))
    (ht₁ : ∀ p ∈ hammersleyCoupledPoissonEvents Z T₁ γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T₁ γ δ, p.1 = q.1 → p = q)
    (ht₂ : ∀ p ∈ hammersleyCoupledPoissonEvents Z T₂ γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T₂ γ δ, p.1 = q.1 → p = q)
    (hfresh : HammersleySinkEventsFresh (hB R).toFinset
      ((hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R).filterMap
        HammersleyCoupledEvent.upper))
    (d₁ d₂ : ℝ)
    (hd₁ : d₁ ∈ hammersleyCoupledCloudUpper B hB (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R \ 
      hammersleyCoupledCloudLower A hA (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R)
    (hrank₁ : ((hammersleyCoupledCloudUpper B hB (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R \ 
      hammersleyCoupledCloudLower A hA (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R).filter
        (fun y => y ≤ d₁)).card = hammersleyRemovedSinkCount
          (hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R))
    (hrank₂ : ((hammersleyCoupledCloudUpper B hB (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R \ 
      hammersleyCoupledCloudLower A hA (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R).filter
        (fun y => y ≤ d₂)).card = hammersleyRemovedSinkCount
          (hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R)) : d₁ ≤ d₂ := by
  let es₁ := hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R
  let es₂ := hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R
  have hp : es₁ <+: es₂ := hammersleyCoupledCloudEvents_time_prefix Z T₁ T₂ γ δ R hT hE₁ hE₂ ht₁ ht₂
  obtain ⟨tail, htail⟩ := hp
  have hA₂ : hammersleyCoupledCloudLower A hA (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R =
      hammersleySinkEvolve (hammersleyCoupledCloudLower A hA
        (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R) (tail.map HammersleyCoupledEvent.lower) := by
    change hammersleySinkEvolve (hA R).toFinset (es₂.map HammersleyCoupledEvent.lower) = _
    rw [← htail, List.map_append]
    simp only [hammersleySinkEvolve, List.foldl_append, hammersleyCoupledCloudLower]
    rfl
  have hB₂ : hammersleyCoupledCloudUpper B hB (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R =
      hammersleySinkEvolve (hammersleyCoupledCloudUpper B hB
        (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R) (tail.filterMap HammersleyCoupledEvent.upper) := by
    change hammersleySinkEvolve (hB R).toFinset (es₂.filterMap HammersleyCoupledEvent.upper) = _
    rw [← htail, List.filterMap_append]
    simp only [hammersleySinkEvolve, List.foldl_append, hammersleyCoupledCloudUpper]
    rfl
  have hfresh' : HammersleySinkEventsFresh
      (hammersleyCoupledCloudUpper B hB (hammersleyCoupledPoissonEvents Z T₁ γ δ) hE₁ ht₁ R)
      (tail.filterMap HammersleyCoupledEvent.upper) := by
    change HammersleySinkEventsFresh (hB R).toFinset (es₂.filterMap HammersleyCoupledEvent.upper) at hfresh
    rw [← htail, List.filterMap_append] at hfresh
    exact HammersleySinkEventsFresh.suffix _ _ _ hfresh
  have hAB₁ := hammersleyCoupledCloud_mono A B hA hB hAB _ hE₁ ht₁ R
  change ((hammersleyCoupledCloudUpper B hB (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R \ 
      hammersleyCoupledCloudLower A hA (hammersleyCoupledPoissonEvents Z T₂ γ δ) hE₂ ht₂ R).filter
        (fun y => y ≤ d₂)).card = hammersleyRemovedSinkCount es₂ at hrank₂
  rw [hA₂, hB₂, ← htail, hammersleyRemovedSinkCount_append] at hrank₂
  exact hammersley_thinnedSink_rank_monotone _ _ hAB₁ tail hfresh' d₁ d₂
    (hammersleyRemovedSinkCount es₁) hd₁ hrank₁ hrank₂

end ParetoPeeling
