import ParetoPeeling.Steps.Sec3.HammersleySecondClass
import ParetoPeeling.Steps.Sec3.HammersleyRestriction

/-! # Spatial order of a Hammersley discrepancy

A sink-driven evolution restricted to a left ray depends only on the
initial configuration and updates in that ray. Consequently a surviving
single discrepancy cannot move left.
-/

namespace ParetoPeeling

/-- Sink removal commutes with restriction to a left ray. -/
theorem hammersleySink_filter_le {α : Type} [LinearOrder α]
    (A : Finset α) (r : α) :
    (hammersleySink A).filter (fun y => y ≤ r) =
      hammersleySink (A.filter (fun y => y ≤ r)) := by
  classical
  let B := A.filter (fun y => y ≤ r)
  by_cases hB : B.Nonempty
  · have hA : A.Nonempty := hB.mono (Finset.filter_subset _ _)
    have hmin : A.min' hA = B.min' hB := by
      apply le_antisymm
      · exact Finset.min'_le A _ (Finset.filter_subset _ _ (Finset.min'_mem B hB))
      · have hm : A.min' hA ≤ r :=
          (Finset.min'_le A _ (Finset.filter_subset _ _ (Finset.min'_mem B hB))).trans
            (Finset.mem_filter.mp (Finset.min'_mem B hB)).2
        exact Finset.min'_le B _ (Finset.mem_filter.mpr ⟨Finset.min'_mem A hA, hm⟩)
    change (if h : A.Nonempty then A.erase (A.min' h) else A).filter (fun y => y ≤ r) =
      if h : B.Nonempty then B.erase (B.min' h) else B
    rw [dif_pos hA, dif_pos hB, ← hmin, Finset.filter_erase]
  · have hBempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    have hsub : (hammersleySink A).filter (fun y => y ≤ r) ⊆ B :=
      Finset.filter_subset_filter _ (hammersleySink_subset A)
    have he : (hammersleySink A).filter (fun y => y ≤ r) = ∅ :=
      Finset.subset_empty.mp (hBempty ▸ hsub)
    change (hammersleySink A).filter (fun y => y ≤ r) = hammersleySink B
    rw [he, hBempty]
    simp [hammersleySink]

/-- Equal configurations on a left ray remain equal there under shared
updates and sinks. -/
theorem hammersleySinkEvolve_filter_le_eq {α : Type} [LinearOrder α]
    (A B : Finset α) (events : List (HammersleySinkEvent α)) (r : α)
    (h : A.filter (fun y => y ≤ r) = B.filter (fun y => y ≤ r)) :
    (hammersleySinkEvolve A events).filter (fun y => y ≤ r) =
      (hammersleySinkEvolve B events).filter (fun y => y ≤ r) := by
  induction events generalizing A B with
  | nil => exact h
  | cons e es ih =>
    cases e with
    | update x =>
      apply ih
      change (hammersleyUpdate A x).filter (fun y => y ≤ r) =
        (hammersleyUpdate B x).filter (fun y => y ≤ r)
      rw [hammersleyUpdate_filter_le, hammersleyUpdate_filter_le, h]
    | sink =>
      apply ih
      change (hammersleySink A).filter (fun y => y ≤ r) =
        (hammersleySink B).filter (fun y => y ≤ r)
      rw [hammersleySink_filter_le, hammersleySink_filter_le, h]

/-- A single extra particle can only move to the right under a shared
update-and-sink evolution. -/
theorem hammersleySinkEvolve_discrepancy_le {α : Type} [LinearOrder α]
    (A : Finset α) (d : α) (events : List (HammersleySinkEvent α))
    (d' : α) (hd' : d' ∉ hammersleySinkEvolve A events)
    (heq : hammersleySinkEvolve (insert d A) events =
      insert d' (hammersleySinkEvolve A events)) : d ≤ d' := by
  classical
  by_contra hn
  have hlt : d' < d := lt_of_not_ge hn
  have hinit : (insert d A).filter (fun y => y ≤ d') =
      A.filter (fun y => y ≤ d') := by
    simp only [Finset.filter_insert, if_neg (not_le_of_gt hlt)]
  have h := hammersleySinkEvolve_filter_le_eq (insert d A) A events d' hinit
  rw [heq] at h
  have hm : d' ∈ (insert d' (hammersleySinkEvolve A events)).filter (fun y => y ≤ d') := by
    simp only [Finset.mem_filter, Finset.mem_insert, true_or, le_refl, and_self]
  rw [h] at hm
  exact hd' (Finset.mem_filter.mp hm).1

end ParetoPeeling
