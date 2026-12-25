import ParetoPeeling.Steps.Sec3.HammersleyIsolatedCutoff

/-! # Extending isolated-particle survival

A surviving isolated discrepancy persists through a later event segment when
that segment is protected by sufficiently many particles.
-/

namespace ParetoPeeling

/-- Update locations of concatenated event lists concatenate. -/
theorem hammersleySinkUpdates_append {α : Type} (xs ys : List (HammersleySinkEvent α)) :
    hammersleySinkUpdates (xs ++ ys) = hammersleySinkUpdates xs ++ hammersleySinkUpdates ys := by
  induction xs with
  | nil => rfl
  | cons e es ih => cases e <;> simp only [List.cons_append, hammersleySinkUpdates,
      List.cons_append, ih]

/-- A particle present after the first segment is disjoint from the later
update locations when all updates are distinct and avoid the initial set. -/
theorem hammersleySinkEvolve_avoids_suffix_updates {α : Type} [LinearOrder α]
    (A : Finset α) (xs ys : List (HammersleySinkEvent α))
    (hnd : (hammersleySinkUpdates (xs ++ ys)).Nodup)
    (hinit : ∀ x ∈ hammersleySinkUpdates (xs ++ ys), x ∉ A) :
    ∀ a ∈ hammersleySinkEvolve A xs, a ∉ hammersleySinkUpdates ys := by
  rw [hammersleySinkUpdates_append] at hnd hinit
  intro a ha hay
  rcases hammersleySinkEvolve_mem_initial_or_update A xs a ha with haA | hax
  · exact hinit a (List.mem_append.mpr (Or.inr hay)) haA
  · exact (List.nodup_append.mp hnd).2.2 a hax a hay rfl

/-- A surviving discrepancy extends through a later segment if more
particles lie to its right than there are later events. -/
theorem hammersleySinkEvolve_isolated_survives_append {α : Type} [LinearOrder α]
    (A S : Finset α) (xs ys : List (HammersleySinkEvent α)) (c d : α)
    (_hc : c ∉ A)
    (hf : HammersleySinkEventsFresh (insert c A) (xs ++ ys))
    (hnd : (hammersleySinkUpdates (xs ++ ys)).Nodup)
    (hinit : ∀ x ∈ hammersleySinkUpdates (xs ++ ys), x ∉ A)
    (hd : d ∉ hammersleySinkEvolve A xs)
    (heq : hammersleySinkEvolve (insert c A) xs = insert d (hammersleySinkEvolve A xs))
    (hS : S ⊆ hammersleySinkEvolve A xs) (hdS : ∀ a ∈ S, d ≤ a)
    (hcount : ys.length < S.card) :
    ∃ d', d' ∉ hammersleySinkEvolve A (xs ++ ys) ∧
      hammersleySinkEvolve (insert c A) (xs ++ ys) =
        insert d' (hammersleySinkEvolve A (xs ++ ys)) := by
  have htail := HammersleySinkEventsFresh.suffix (insert c A) xs ys hf
  rw [heq] at htail
  have havoid := hammersleySinkEvolve_avoids_suffix_updates A xs ys hnd hinit
  obtain ⟨d', hd', heq'⟩ := hammersleySinkEvolve_isolated_survives_of_many_sources
    (hammersleySinkEvolve A xs) S hS ys d hd hdS hcount (fun a ha => havoid a (hS ha)) htail
  refine ⟨d', ?_, ?_⟩
  · simpa only [hammersleySinkEvolve, List.foldl_append] using hd'
  · simp only [hammersleySinkEvolve, List.foldl_append]
    have heq0 := heq
    simp only [hammersleySinkEvolve] at heq0 heq'
    rw [heq0]
    exact heq'

end ParetoPeeling
