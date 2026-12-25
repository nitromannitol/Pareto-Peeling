import ParetoPeeling.Steps.Sec3.HammersleyRestriction

/-! # Flux across a particle cutoff

The increase in the number of particles below a cutoff is the number of
updates below it with no particle between the update and the cutoff.
-/

namespace ParetoPeeling

/-- A fresh update changes the count below a cutoff precisely when it is below
that cutoff and there is no particle strictly between them. -/
theorem card_hammersleyUpdate_filter_le_eq {α : Type} [LinearOrder α]
    (A : Finset α) (x r : α) (hx : x ∉ A) :
    ((hammersleyUpdate A x).filter (fun y => y ≤ r)).card =
      (A.filter (fun y => y ≤ r)).card +
        if x ≤ r ∧ ¬ ∃ y ∈ A, x < y ∧ y ≤ r then 1 else 0 := by
  classical
  rw [hammersleyUpdate_filter_le]
  by_cases hxr : x ≤ r
  · rw [if_pos hxr]
    have hx' : x ∉ A.filter (fun y => y ≤ r) := by
      intro h
      exact hx (Finset.mem_filter.mp h).1
    by_cases h : ∃ y ∈ A, x < y ∧ y ≤ r
    · have hr : ∃ y ∈ A.filter (fun y => y ≤ r), x < y := by
        obtain ⟨y, hy, hxy, hyr⟩ := h
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyr⟩, hxy⟩
      rw [card_hammersleyUpdate_of_exists_right _ _ hx' hr]
      simp [hxr, h]
    · have hr : ∀ y ∈ A.filter (fun y => y ≤ r), y ≤ x := by
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        exact le_of_not_gt (fun hxy => h ⟨y, hy'.1, hxy, hy'.2⟩)
      rw [card_hammersleyUpdate_of_no_right _ _ hx' hr]
      simp [hxr, h]
  · rw [if_neg hxr]
    simp [hxr]

/-- The number of particle arrivals through a cutoff during a finite list of
updates, counting the configuration immediately before each update. -/
noncomputable def hammersleyFlux {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) (r : α) : ℕ := by
  classical
  exact match points with
  | [] => 0
  | x :: xs => (if x ≤ r ∧ ¬ ∃ y ∈ A, x < y ∧ y ≤ r then 1 else 0) +
      hammersleyFlux (hammersleyUpdate A x) xs r

/-- The finite-time flux equals the change in particle count below the cutoff. -/
theorem card_hammersleyEvolve_filter_le_eq_add_flux {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) (r : α) (hnd : points.Nodup)
    (hfresh : ∀ x ∈ points, x ∉ A) :
    ((hammersleyEvolve A points).filter (fun y => y ≤ r)).card =
      (A.filter (fun y => y ≤ r)).card + hammersleyFlux A points r := by
  classical
  induction points generalizing A with
  | nil => simp [hammersleyEvolve, hammersleyFlux]
  | cons x xs ih =>
    have hx : x ∉ A := hfresh x (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hfresh' : ∀ y ∈ xs, y ∉ hammersleyUpdate A x := by
      intro y hy hy'
      rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert A x hy') with hyx | hyA
      · exact hnd'.1 (hyx ▸ hy)
      · exact hfresh y (List.mem_cons_of_mem x hy) hyA
    change ((hammersleyEvolve (hammersleyUpdate A x) xs).filter (fun y => y ≤ r)).card = _
    rw [ih _ hnd'.2 hfresh', card_hammersleyUpdate_filter_le_eq A x r hx]
    simp only [hammersleyFlux]
    omega

/-- Conservation of particles in an interval: its final population plus the
flux through its left endpoint equals its initial population plus the flux
through its right endpoint. -/
theorem card_hammersleyEvolve_interval_add_flux {α : Type} [LinearOrder α]
    (A : Finset α) (points : List α) (l r : α) (hlr : l ≤ r)
    (hnd : points.Nodup) (hfresh : ∀ x ∈ points, x ∉ A) :
    ((hammersleyEvolve A points).filter (fun y => l < y ∧ y ≤ r)).card +
        hammersleyFlux A points l =
      (A.filter (fun y => l < y ∧ y ≤ r)).card + hammersleyFlux A points r := by
  classical
  have hsplit (B : Finset α) :
      (B.filter (fun y => y ≤ r)).card =
        (B.filter (fun y => y ≤ l)).card +
          (B.filter (fun y => l < y ∧ y ≤ r)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := B.filter (fun y => y ≤ r))
      (fun y => y ≤ l)
    have hleft : (B.filter (fun y => y ≤ r)).filter (fun y => y ≤ l) =
        B.filter (fun y => y ≤ l) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlr⟩, h.2⟩⟩
    have hright : (B.filter (fun y => y ≤ r)).filter (fun y => ¬ y ≤ l) =
        B.filter (fun y => l < y ∧ y ≤ r) := by
      ext y
      simp only [Finset.mem_filter, not_le]
      tauto
    rw [hleft, hright] at h
    exact h.symm
  have hl := card_hammersleyEvolve_filter_le_eq_add_flux A points l hnd hfresh
  have hr := card_hammersleyEvolve_filter_le_eq_add_flux A points r hnd hfresh
  rw [hsplit (hammersleyEvolve A points), hsplit A] at hr
  omega

end ParetoPeeling
