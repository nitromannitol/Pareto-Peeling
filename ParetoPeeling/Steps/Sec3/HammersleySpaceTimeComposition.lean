import ParetoPeeling.Steps.Sec3.HammersleySpaceTime

/-! # Composition of space-time particle evolutions

When every update in one cloud precedes every update in another, evolving
through the two clouds successively agrees with evolving through their union.
-/

namespace ParetoPeeling

/-- The ordered list for two time-separated clouds is the concatenation of
their ordered lists. -/
theorem hammersleyOrderedUpdates_union {α β : Type} [LinearOrder α] [LinearOrder β]
    (E F : Set (α × β))
    (hE : HammersleyUpdatesLeftFinite E) (hF : HammersleyUpdatesLeftFinite F)
    (hEF : HammersleyUpdatesLeftFinite (E ∪ F))
    (hEties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    (hFties : ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q)
    (hEFties : ∀ p ∈ E ∪ F, ∀ q ∈ E ∪ F, p.1 = q.1 → p = q)
    (hbefore : ∀ p ∈ E, ∀ q ∈ F, p.1 < q.1) (r : β) :
    hammersleyOrderedUpdates (E ∪ F) hEF hEFties r =
      hammersleyOrderedUpdates E hE hEties r ++ hammersleyOrderedUpdates F hF hFties r := by
  classical
  let rel (p q : α × β) : Prop := p.1 < q.1
  letI : Std.Irrefl rel := ⟨fun p => lt_irrefl p.1⟩
  apply List.Pairwise.eq_of_mem_iff (r := rel)
  · exact pairwise_hammersleyOrderedUpdates (E ∪ F) hEF hEFties r
  · apply List.pairwise_append.mpr
    refine ⟨pairwise_hammersleyOrderedUpdates E hE hEties r,
      pairwise_hammersleyOrderedUpdates F hF hFties r, ?_⟩
    intro p hp q hq
    exact hbefore p ((mem_hammersleyOrderedUpdates E hE hEties r p).mp hp).1
      q ((mem_hammersleyOrderedUpdates F hF hFties r q).mp hq).1
  · intro p
    simp only [mem_hammersleyOrderedUpdates, Set.mem_union, List.mem_append]
    tauto

/-- Evolution through two time-separated space-time clouds composes. -/
theorem hammersleyCloudEvolve_union {α β : Type} [LinearOrder α] [LinearOrder β]
    (A : Set β) (hA : HammersleyLeftFinite A) (E F : Set (α × β))
    (hE : HammersleyUpdatesLeftFinite E) (hF : HammersleyUpdatesLeftFinite F)
    (hEF : HammersleyUpdatesLeftFinite (E ∪ F))
    (hEties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    (hFties : ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q)
    (hEFties : ∀ p ∈ E ∪ F, ∀ q ∈ E ∪ F, p.1 = q.1 → p = q)
    (hbefore : ∀ p ∈ E, ∀ q ∈ F, p.1 < q.1) :
    hammersleyCloudEvolve (hammersleyCloudEvolve A hA E hE hEties)
        (hammersleyCloudEvolve_leftFinite A hA E hE hEties) F hF hFties =
      hammersleyCloudEvolve A hA (E ∪ F) hEF hEFties := by
  classical
  ext x
  change x ∈ hammersleyCloudTruncated (hammersleyCloudEvolve A hA E hE hEties)
      (hammersleyCloudEvolve_leftFinite A hA E hE hEties) F hF hFties x ↔
    x ∈ hammersleyCloudTruncated A hA (E ∪ F) hEF hEFties x
  have hinit : (hammersleyCloudEvolve_leftFinite A hA E hE hEties x).toFinset =
      hammersleyCloudTruncated A hA E hE hEties x := by
    apply Finset.coe_injective
    simpa only [Set.Finite.coe_toFinset] using hammersleyCloudEvolve_inter_Iic A hA E hE hEties x
  simp only [hammersleyCloudTruncated, hinit,
    hammersleyOrderedUpdates_union E F hE hF hEF hEties hFties hEFties hbefore x,
    List.map_append, hammersleyEvolve, List.foldl_append]

end ParetoPeeling
