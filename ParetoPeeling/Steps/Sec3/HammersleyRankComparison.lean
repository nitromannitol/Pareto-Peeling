import ParetoPeeling.Steps.Sec3.HammersleyRankMotion
import ParetoPeeling.Steps.Sec3.HammersleySecondClassOrder

/-! # Comparison of Hammersley discrepancies

A ranked discrepancy and an isolated discrepancy retain their order under
a shared fresh update.
-/

namespace ParetoPeeling

/-- An update preserves the count in a left ray when an existing particle
lies between the update location and the cutoff. -/
theorem card_hammersleyUpdate_filter_le_of_between {α : Type} [LinearOrder α]
    (A : Finset α) (x r y : α) (hx : x ∉ A) (hy : y ∈ A)
    (hxy : x < y) (hyr : y ≤ r) :
    ((hammersleyUpdate A x).filter (fun z => z ≤ r)).card =
      (A.filter (fun z => z ≤ r)).card := by
  rw [hammersleyUpdate_filter_le, if_pos (hxy.le.trans hyr)]
  apply card_hammersleyUpdate_of_exists_right
  · intro h
    exact hx (Finset.mem_filter.mp h).1
  · exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyr⟩, hxy⟩

/-- An update to the right of a cutoff leaves the discrepancies on the
left ray unchanged. -/
theorem hammersleyUpdate_sdiff_filter_le_of_gt {α : Type} [LinearOrder α]
    (A B : Finset α) (x d : α) (hdx : d < x) :
    (hammersleyUpdate B x \ hammersleyUpdate A x).filter (fun y => y ≤ d) =
      (B \ A).filter (fun y => y ≤ d) := by
  classical
  have hB := hammersleyUpdate_filter_le B x d
  have hA := hammersleyUpdate_filter_le A x d
  rw [if_neg (not_le_of_gt hdx)] at hB hA
  ext y
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  have hyB : (y ∈ hammersleyUpdate B x ∧ y ≤ d) ↔ (y ∈ B ∧ y ≤ d) := by
    simpa only [Finset.mem_filter] using Finset.ext_iff.mp hB y
  have hyA : (y ∈ hammersleyUpdate A x ∧ y ≤ d) ↔ (y ∈ A ∧ y ≤ d) := by
    simpa only [Finset.mem_filter] using Finset.ext_iff.mp hA y
  tauto

/-- Under a shared fresh update, a ranked discrepancy cannot overtake a
surviving isolated discrepancy that was initially to its right. -/
theorem hammersleyUpdate_rank_le_isolated {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (x d c d' c' : α) (k : ℕ)
    (hxB : x ∉ B) (hxc : x ≠ c) (hc : c ∉ A)
    (hd : d ∈ B \ A) (hdc : d ≤ c)
    (hrank : ((B \ A).filter (fun y => y ≤ d)).card = k)
    (hc' : c' ∉ hammersleyUpdate A x)
    (heq : hammersleyUpdate (insert c A) x = insert c' (hammersleyUpdate A x))
    (hd' : d' ∈ hammersleyUpdate B x \ hammersleyUpdate A x)
    (hrank' : (((hammersleyUpdate B x) \ (hammersleyUpdate A x)).filter
      (fun y => y ≤ d')).card = k) : d' ≤ c' := by
  classical
  have hcc : c ≤ c' := by
    apply hammersleySinkEvolve_discrepancy_le A c [.update x] c'
    · exact hc'
    · exact heq
  have hdc' : d ≤ c' := hdc.trans hcc
  have hsub := hammersleyUpdate_mono hAB x
  have hxd : x ≠ d := fun h => hxB (h ▸ (Finset.mem_sdiff.mp hd).1)
  rcases lt_or_gt_of_ne hxd with hxd | hdx
  · have hcB : ((hammersleyUpdate B x).filter (fun y => y ≤ c')).card =
        (B.filter (fun y => y ≤ c')).card :=
      card_hammersleyUpdate_filter_le_of_between B x c' d hxB (Finset.mem_sdiff.mp hd).1 hxd hdc'
    have hxC : x ∉ insert c A := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hxc, fun h => hxB (hAB h)⟩
    have hcC : ((hammersleyUpdate (insert c A) x).filter (fun y => y ≤ c')).card =
        ((insert c A).filter (fun y => y ≤ c')).card :=
      card_hammersleyUpdate_filter_le_of_between (insert c A) x c' c hxC
        (Finset.mem_insert_self _ _) (hxd.trans_le hdc) hcc
    have hbefore : ((insert c A).filter (fun y => y ≤ c')).card =
        (A.filter (fun y => y ≤ c')).card + 1 := by
      rw [Finset.filter_insert, if_pos hcc, Finset.card_insert_of_notMem]
      intro h
      exact hc (Finset.mem_filter.mp h).1
    have hafter : ((hammersleyUpdate (insert c A) x).filter (fun y => y ≤ c')).card =
        ((hammersleyUpdate A x).filter (fun y => y ≤ c')).card + 1 := by
      rw [heq, Finset.filter_insert, if_pos le_rfl, Finset.card_insert_of_notMem]
      intro h
      exact hc' (Finset.mem_filter.mp h).1
    have hcA : ((hammersleyUpdate A x).filter (fun y => y ≤ c')).card =
        (A.filter (fun y => y ≤ c')).card := by omega
    have hgap : (((hammersleyUpdate B x) \ (hammersleyUpdate A x)).filter
        (fun y => y ≤ c')).card = ((B \ A).filter (fun y => y ≤ c')).card := by
      rw [Finset.card_filter_sdiff_eq_sub _ _ hsub, Finset.card_filter_sdiff_eq_sub _ _ hAB,
        hcB, hcA]
    have hlarge : k ≤ ((B \ A).filter (fun y => y ≤ c')).card := by
      rw [← hrank]
      apply Finset.card_le_card
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
        (Finset.mem_filter.mp hy).2.trans hdc'⟩
    by_contra hn
    have hlt := Finset.card_filter_lt_of_mem
      (hammersleyUpdate B x \ hammersleyUpdate A x) hd' (lt_of_not_ge hn)
    rw [hrank', hgap] at hlt
    omega
  · have hfilt := hammersleyUpdate_sdiff_filter_le_of_gt A B x d hdx
    by_contra hn
    have hdd' : d < d' := hdc'.trans_lt (lt_of_not_ge hn)
    have hlt := Finset.card_filter_lt_of_mem
      (hammersleyUpdate B x \ hammersleyUpdate A x) hd' hdd'
    rw [hfilt, hrank, hrank'] at hlt
    omega

end ParetoPeeling
