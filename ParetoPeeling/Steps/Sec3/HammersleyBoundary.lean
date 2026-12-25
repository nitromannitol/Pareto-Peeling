import ParetoPeeling.Steps.Sec3.HammersleyUpdate

/-! # Boundary particles in finite Hammersley evolutions

Adding initial particles changes the final count by at most their number,
when both evolutions use the same distinct fresh updates.
-/

namespace ParetoPeeling

/-- Under the same distinct fresh updates, the excess particle count of a
larger configuration never increases. -/
theorem hammersleyEvolve_card_gap_le {α : Type} [LinearOrder α]
    {A B : Finset α} (hAB : A ⊆ B) (points : List α)
    (hnd : points.Nodup) (hfresh : ∀ x ∈ points, x ∉ B) :
    (hammersleyEvolve B points).card - (hammersleyEvolve A points).card ≤ B.card - A.card := by
  classical
  induction points generalizing A B with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hx : x ∉ B := hfresh x (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hfresh' : ∀ y ∈ xs, y ∉ hammersleyUpdate B x := by
      intro y hy hy'
      have hmem := hammersleyUpdate_subset_insert B x hy'
      rcases Finset.mem_insert.mp hmem with hyx | hyB
      · exact hnd'.1 (hyx ▸ hy)
      · exact hfresh y (List.mem_cons_of_mem x hy) hyB
    change (hammersleyEvolve (hammersleyUpdate B x) xs).card -
      (hammersleyEvolve (hammersleyUpdate A x) xs).card ≤ B.card - A.card
    exact (ih (hammersleyUpdate_mono hAB x) hnd'.2 hfresh').trans
      (hammersleyUpdate_card_gap_le hAB x hx)

/-- Initial particles can increase the final particle count by at most the
number initially added. -/
theorem hammersleyEvolve_card_le_empty_add {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) (hnd : points.Nodup)
    (hfresh : ∀ x ∈ points, x ∉ A) :
    (hammersleyEvolve A points).card ≤ (hammersleyEvolve ∅ points).card + A.card := by
  have hgap := hammersleyEvolve_card_gap_le (Finset.empty_subset A) points hnd hfresh
  have hmono := Finset.card_le_card (hammersleyEvolve_mono (Finset.empty_subset A) points)
  simp only [Finset.card_empty, Nat.sub_zero] at hgap
  omega

/-- Starting with extra particles cannot decrease the final particle count. -/
theorem hammersleyEvolve_empty_card_le {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) :
    (hammersleyEvolve ∅ points).card ≤ (hammersleyEvolve A points).card :=
  Finset.card_le_card (hammersleyEvolve_mono (Finset.empty_subset A) points)

end ParetoPeeling
