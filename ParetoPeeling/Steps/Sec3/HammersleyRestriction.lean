import ParetoPeeling.Steps.Sec3.HammersleyUpdate

/-! # Restriction of Hammersley evolutions

A particle update on the left of a cutoff depends only on the particles on
that side. Updates to the right do not affect them.
-/

namespace ParetoPeeling

/-- Restricting a finite update to the left of a cutoff agrees with updating
only the restricted configuration, or doing nothing when the update is right
of the cutoff. -/
theorem hammersleyUpdate_filter_le {α : Type} [LinearOrder α]
    (A : Finset α) (x r : α) :
    (hammersleyUpdate A x).filter (fun y => y ≤ r) =
      if x ≤ r then hammersleyUpdate (A.filter (fun y => y ≤ r)) x
      else A.filter (fun y => y ≤ r) := by
  classical
  let R := A.filter (fun y => x < y)
  let S := (A.filter (fun y => y ≤ r)).filter (fun y => x < y)
  by_cases hx : x ≤ r
  · rw [if_pos hx]
    by_cases hS : S.Nonempty
    · have hR : R.Nonempty := by
        obtain ⟨y, hy⟩ := hS
        exact ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1,
          (Finset.mem_filter.mp hy).2⟩⟩
      have hminR : R.min' hR ∈ S := by
        have hmR := Finset.mem_filter.mp (Finset.min'_mem R hR)
        obtain ⟨y, hy⟩ := hS
        have hy' := Finset.mem_filter.mp hy
        have hyr := (Finset.mem_filter.mp hy'.1).2
        have hyR : y ∈ R := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy'.1).1, hy'.2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmR.1,
          (Finset.min'_le R y hyR).trans hyr⟩, hmR.2⟩
      have heq : R.min' hR = S.min' hS := by
        apply le_antisymm
        · have hm := Finset.mem_filter.mp (Finset.min'_mem S hS)
          exact Finset.min'_le R _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm.1).1, hm.2⟩)
        · exact Finset.min'_le S _ hminR
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).filter
        (fun y => y ≤ r) =
        if h : S.Nonempty then insert x ((A.filter (fun y => y ≤ r)).erase (S.min' h))
        else insert x (A.filter (fun y => y ≤ r))
      rw [dif_pos hR, dif_pos hS, ← heq, Finset.filter_insert, if_pos hx, Finset.filter_erase]
    · have hnone : ∀ y ∈ A, x < y → ¬ y ≤ r := by
        intro y hy hxy hyr
        exact hS ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy, hyr⟩, hxy⟩⟩
      by_cases hR : R.Nonempty
      · have hm := Finset.mem_filter.mp (Finset.min'_mem R hR)
        have hmnot : R.min' hR ∉ A.filter (fun y => y ≤ r) := by
          simp only [Finset.mem_filter, not_and]
          exact fun _ => hnone _ hm.1 hm.2
        change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).filter
          (fun y => y ≤ r) =
          if h : S.Nonempty then insert x ((A.filter (fun y => y ≤ r)).erase (S.min' h))
          else insert x (A.filter (fun y => y ≤ r))
        rw [dif_pos hR, dif_neg hS, Finset.filter_insert, if_pos hx, Finset.filter_erase,
          Finset.erase_eq_of_notMem hmnot]
      · change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).filter
          (fun y => y ≤ r) =
          if h : S.Nonempty then insert x ((A.filter (fun y => y ≤ r)).erase (S.min' h))
          else insert x (A.filter (fun y => y ≤ r))
        rw [dif_neg hR, dif_neg hS, Finset.filter_insert, if_pos hx]
  · rw [if_neg hx]
    by_cases hR : R.Nonempty
    · have hm := Finset.mem_filter.mp (Finset.min'_mem R hR)
      have hmnot : R.min' hR ∉ A.filter (fun y => y ≤ r) := by
        simp only [Finset.mem_filter, not_and]
        intro _ hmr
        exact hx (hm.2.le.trans hmr)
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).filter
        (fun y => y ≤ r) = _
      rw [dif_pos hR, Finset.filter_insert, if_neg hx, Finset.filter_erase,
        Finset.erase_eq_of_notMem hmnot]
    · change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A).filter
        (fun y => y ≤ r) = _
      rw [dif_neg hR, Finset.filter_insert, if_neg hx]

/-- Restricting a finite evolution to the left of a cutoff depends only on
initial particles and update points on that side. -/
theorem hammersleyEvolve_filter_le {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) (r : α) :
    (hammersleyEvolve A points).filter (fun y => y ≤ r) =
      hammersleyEvolve (A.filter (fun y => y ≤ r)) (points.filter (fun y => decide (y ≤ r))) := by
  classical
  induction points generalizing A with
  | nil => rfl
  | cons x xs ih =>
    change (hammersleyEvolve (hammersleyUpdate A x) xs).filter (fun y => y ≤ r) = _
    rw [ih, hammersleyUpdate_filter_le]
    by_cases hx : x ≤ r
    · simp only [List.filter_cons, decide_eq_true_eq, if_pos hx, hammersleyEvolve, List.foldl_cons]
    · simp only [List.filter_cons, decide_eq_true_eq, if_neg hx]

end ParetoPeeling
