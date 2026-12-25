import ParetoPeeling.Steps.Sec3.HammersleySecondClass

/-! # Motion of a Hammersley discrepancy

A single extra particle is unchanged by updates to its right. If an update
finds it as the first particle to its right, the discrepancy moves to the
ordinary successor or coalesces when no successor exists.
-/

namespace ParetoPeeling

/-- An update at or to the right of a discrepancy leaves the coupled
configurations differing by at most the same extra point. -/
theorem hammersleyUpdate_insert_discrepancy_of_le {α : Type} [LinearOrder α]
    (A : Finset α) (d x : α) (hdx : d ≤ x) :
    hammersleyUpdate (insert d A) x = insert d (hammersleyUpdate A x) := by
  classical
  let R := A.filter (fun y => x < y)
  have hR : (insert d A).filter (fun y => x < y) = R := by
    simp only [Finset.filter_insert, if_neg (not_lt_of_ge hdx), R]
  change (if h : ((insert d A).filter (fun y => x < y)).Nonempty then
      insert x ((insert d A).erase (((insert d A).filter (fun y => x < y)).min' h))
    else insert x (insert d A)) =
      insert d (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A)
  rw [hR]
  split_ifs with h
  · have hmin : x < R.min' h := (Finset.mem_filter.mp (Finset.min'_mem R h)).2
    have hne : R.min' h ≠ d := ne_of_gt (lt_of_le_of_lt hdx hmin)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.insert_comm]
  · exact Finset.insert_comm _ _ _

/-- An update at the discrepancy makes the two configurations coalesce. -/
theorem hammersleyUpdate_discrepancy_hit {α : Type} [LinearOrder α]
    (A : Finset α) (d : α) :
    hammersleyUpdate (insert d A) d = hammersleyUpdate A d := by
  rw [hammersleyUpdate_insert_discrepancy_of_le A d d le_rfl,
    Finset.insert_eq_of_mem (mem_hammersleyUpdate A d)]

/-- When an ordinary particle lies first between the update and the
extra particle, the discrepancy remains at the same location. -/
theorem hammersleyUpdate_discrepancy_unmoved_of_first {α : Type} [LinearOrder α]
    (A : Finset α) (d x a : α) (ha : a ∈ A) (hxa : x < a) (had : a < d)
    (haFirst : ∀ b ∈ A, x < b → a ≤ b) :
    hammersleyUpdate (insert d A) x = insert d (hammersleyUpdate A x) := by
  classical
  have hfirst : ∀ b ∈ insert d A, x < b → a ≤ b := by
    intro b hb hxb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact had.le
    · exact haFirst b hb hxb
  rw [hammersleyUpdate_eq_of_first (insert d A) x a (Finset.mem_insert_of_mem ha) hxa hfirst,
    hammersleyUpdate_eq_of_first A x a ha hxa haFirst,
    Finset.erase_insert_of_ne (ne_of_gt had), Finset.insert_comm]

/-- When the discrepancy is the first particle to the right of an update,
it moves to the first ordinary successor. -/
theorem hammersleyUpdate_discrepancy_moves {α : Type} [LinearOrder α]
    (A : Finset α) (d x a : α) (hd : d ∉ A) (hxd : x < d)
    (hdFirst : ∀ b ∈ A, x < b → d ≤ b) (ha : a ∈ A) (hxa : x < a)
    (haFirst : ∀ b ∈ A, x < b → a ≤ b) :
    hammersleyUpdate (insert d A) x = insert a (hammersleyUpdate A x) := by
  classical
  rw [hammersleyUpdate_insert_first A x d hd hxd hdFirst,
    hammersleyUpdate_eq_of_first A x a ha hxa haFirst,
    Finset.insert_comm a x, Finset.insert_erase ha]

/-- If an update finds the discrepancy first and no ordinary particle lies
to its right, the two coupled configurations coalesce. -/
theorem hammersleyUpdate_discrepancy_coalesces {α : Type} [LinearOrder α]
    (A : Finset α) (d x : α) (hd : d ∉ A) (hxd : x < d)
    (hno : ∀ b ∈ A, ¬ x < b) :
    hammersleyUpdate (insert d A) x = hammersleyUpdate A x := by
  classical
  have hfirst : ∀ b ∈ A, x < b → d ≤ b := fun b hb hxb => (hno b hb hxb).elim
  rw [hammersleyUpdate_insert_first A x d hd hxd hfirst]
  unfold hammersleyUpdate
  have hR : ¬ (A.filter (fun y => x < y)).Nonempty := by
    rintro ⟨b, hb⟩
    exact hno b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
  rw [dif_neg hR]

/-- A sink leaves the discrepancy unchanged when an ordinary particle lies
strictly to its left. -/
theorem hammersleySink_discrepancy_unmoved {α : Type} [LinearOrder α]
    (A : Finset α) (d : α) (hA : A.Nonempty) (hd : A.min' hA < d) :
    hammersleySink (insert d A) = insert d (hammersleySink A) := by
  classical
  have hB : (insert d A).Nonempty := ⟨d, Finset.mem_insert_self _ _⟩
  have hmin : (insert d A).min' hB = A.min' hA := by
    apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem _ _)))
    apply Finset.le_min'
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hd.le
    · exact Finset.min'_le A b hb
  simp only [hammersleySink, dif_pos hA, dif_pos hB, hmin]
  exact Finset.erase_insert_of_ne (ne_of_gt hd)

/-- If the discrepancy is the leftmost particle, a sink moves it to the
first ordinary particle. -/
theorem hammersleySink_discrepancy_moves {α : Type} [LinearOrder α]
    (A : Finset α) (d : α) (hA : A.Nonempty) (hfirst : ∀ b ∈ A, d < b) :
    hammersleySink (insert d A) = insert (A.min' hA) (hammersleySink A) := by
  rw [hammersleySink_insert_of_first A d hfirst, insert_min_hammersleySink A hA]

/-- A sink removes the only extra particle when no ordinary particle remains. -/
theorem hammersleySink_discrepancy_coalesces {α : Type} [LinearOrder α] (d : α) :
    hammersleySink (insert d ∅) = hammersleySink (∅ : Finset α) := by
  rw [hammersleySink_insert_of_first (∅ : Finset α) d (by simp)]
  simp [hammersleySink]

end ParetoPeeling
