import ParetoPeeling.Steps.Sec3.HammersleyCloudCoupling

/-! # Coupled particle discrepancies

The number of unmatched particles cannot increase under shared fresh updates.
-/

namespace ParetoPeeling

/-- The total number of unmatched particles in two finite configurations
cannot increase under the same distinct fresh updates. -/
theorem hammersleyEvolve_unmatched_le {α : Type} [LinearOrder α]
    (A B : Finset α) (points : List α) (hnd : points.Nodup)
    (hfresh : ∀ x ∈ points, x ∉ A ∪ B) :
    (hammersleyEvolve A points \ hammersleyEvolve B points).card +
      (hammersleyEvolve B points \ hammersleyEvolve A points).card ≤
        (A \ B).card + (B \ A).card := by
  classical
  induction points generalizing A B with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hx : x ∉ A ∪ B := hfresh x (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hfresh' : ∀ y ∈ xs, y ∉ hammersleyUpdate A x ∪ hammersleyUpdate B x := by
      intro y hy hy'
      have hmem : y ∈ insert x (A ∪ B) := by
        rcases Finset.mem_union.mp hy' with hyA | hyB
        · rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert A x hyA) with hyx | hyA
          · exact Finset.mem_insert.mpr (Or.inl hyx)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left B hyA))
        · rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert B x hyB) with hyx | hyB
          · exact Finset.mem_insert.mpr (Or.inl hyx)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right A hyB))
      rcases Finset.mem_insert.mp hmem with hyx | hyAB
      · exact hnd'.1 (hyx ▸ hy)
      · exact hfresh y (List.mem_cons_of_mem x hy) hyAB
    change (hammersleyEvolve (hammersleyUpdate A x) xs \ hammersleyEvolve (hammersleyUpdate B x) xs).card +
      (hammersleyEvolve (hammersleyUpdate B x) xs \ hammersleyEvolve (hammersleyUpdate A x) xs).card ≤ _
    exact (ih _ _ hnd'.2 hfresh').trans (hammersleyUpdate_unmatched_le A B x hx)

/-- On any left ray, the unmatched count of coupled space-time evolutions is
at most its initial count when all spatial updates are distinct and fresh. -/
theorem hammersleyCloudTruncated_unmatched_le {α β : Type} [LinearOrder α] [LinearOrder β]
    (A B : Set β) (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B)
    (E : Set (α × β)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : β)
    (hspace : ∀ p ∈ E, ∀ q ∈ E, p.2 = q.2 → p = q)
    (hfresh : ∀ p ∈ E, p.2 ∉ A ∪ B) :
    (hammersleyCloudTruncated A hA E hE hties r \ hammersleyCloudTruncated B hB E hE hties r).card +
      (hammersleyCloudTruncated B hB E hE hties r \ hammersleyCloudTruncated A hA E hE hties r).card ≤
        ((hA r).toFinset \ (hB r).toFinset).card + ((hB r).toFinset \ (hA r).toFinset).card := by
  classical
  let L := hammersleyOrderedUpdates E hE hties r
  have ht : L.Pairwise (fun p q => p.1 < q.1) := pairwise_hammersleyOrderedUpdates E hE hties r
  have hnd : L.Nodup := ht.imp (fun hpq he => (ne_of_lt hpq) (congrArg Prod.fst he))
  have hnd' : (L.map Prod.snd).Nodup := by
    apply (List.nodup_map_iff_inj_on hnd).mpr
    intro p hp q hq he
    exact hspace p ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
      q ((mem_hammersleyOrderedUpdates E hE hties r q).mp hq).1 he
  have hf : ∀ y ∈ L.map Prod.snd, y ∉ (hA r).toFinset ∪ (hB r).toFinset := by
    intro y hy hyAB
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have hpE := ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
    apply hfresh p hpE
    rcases Finset.mem_union.mp hyAB with hpA | hpB
    · have h : p.2 ∈ A ∩ Set.Iic r := by simpa using hpA
      exact Or.inl h.1
    · have h : p.2 ∈ B ∩ Set.Iic r := by simpa using hpB
      exact Or.inr h.1
  exact hammersleyEvolve_unmatched_le _ _ (L.map Prod.snd) hnd' hf

end ParetoPeeling
