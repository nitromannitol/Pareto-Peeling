import ParetoPeeling.Steps.Sec3.HammersleyRankComparison

/-! # Sink comparisons for Hammersley discrepancies

Shared sinks and sinks omitted from the upper process preserve the order of a
ranked discrepancy and a surviving isolated discrepancy.
-/

namespace ParetoPeeling

/-- If an isolated discrepancy survives a sink, the underlying configuration
loses one particle below its new location. -/
theorem hammersleySink_isolated_filter_count {α : Type} [LinearOrder α]
    (A : Finset α) (c c' : α) (hc : c ∉ A)
    (hc' : c' ∉ hammersleySink A)
    (heq : hammersleySink (insert c A) = insert c' (hammersleySink A)) :
    c ≤ c' ∧ ((hammersleySink A).filter (fun y => y ≤ c')).card + 1 =
      (A.filter (fun y => y ≤ c')).card := by
  classical
  have hcc : c ≤ c' := by
    apply hammersleySinkEvolve_discrepancy_le A c [.sink] c'
    · exact hc'
    · exact heq
  have hcount := card_hammersleySink_filter_le_add (insert c A) c'
  have hmem : ∃ y ∈ insert c A, y ≤ c' := ⟨c, Finset.mem_insert_self _ _, hcc⟩
  rw [if_pos hmem, heq, Finset.filter_insert, if_pos le_rfl,
    Finset.card_insert_of_notMem, Finset.filter_insert, if_pos hcc,
    Finset.card_insert_of_notMem] at hcount
  · exact ⟨hcc, by omega⟩
  · intro h
    exact hc (Finset.mem_filter.mp h).1
  · intro h
    exact hc' (Finset.mem_filter.mp h).1

/-- A shared sink preserves the order of the ranked and isolated
surviving discrepancies. -/
theorem hammersleySink_rank_le_isolated {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (d c d' c' : α) (k : ℕ)
    (hc : c ∉ A) (hd : d ∈ B \ A) (hdc : d ≤ c)
    (hrank : ((B \ A).filter (fun y => y ≤ d)).card = k)
    (hc' : c' ∉ hammersleySink A)
    (heq : hammersleySink (insert c A) = insert c' (hammersleySink A))
    (hd' : d' ∈ hammersleySink B \ hammersleySink A)
    (hrank' : ((hammersleySink B \ hammersleySink A).filter (fun y => y ≤ d')).card = k) :
    d' ≤ c' := by
  classical
  obtain ⟨hcc, hcountA⟩ := hammersleySink_isolated_filter_count A c c' hc hc' heq
  have hdc' := hdc.trans hcc
  have hcountB := card_hammersleySink_filter_le_add B c'
  have hex : ∃ y ∈ B, y ≤ c' := ⟨d, (Finset.mem_sdiff.mp hd).1, hdc'⟩
  rw [if_pos hex] at hcountB
  have hsub := hammersleySink_mono hAB
  have hgap : ((hammersleySink B \ hammersleySink A).filter (fun y => y ≤ c')).card =
      ((B \ A).filter (fun y => y ≤ c')).card := by
    rw [Finset.card_filter_sdiff_eq_sub _ _ hsub, Finset.card_filter_sdiff_eq_sub _ _ hAB]
    omega
  have hlarge : k ≤ ((B \ A).filter (fun y => y ≤ c')).card := by
    rw [← hrank]
    apply Finset.card_le_card
    intro y hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
      (Finset.mem_filter.mp hy).2.trans hdc'⟩
  by_contra hn
  have hlt := Finset.card_filter_lt_of_mem (hammersleySink B \ hammersleySink A)
    hd' (lt_of_not_ge hn)
  rw [hrank', hgap] at hlt
  omega

/-- When a sink is omitted from the upper configuration, the ranked
position stays to the left of the isolated discrepancy while its rank rises
by one. -/
theorem hammersleyRemovedSink_rank_le_isolated {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (d c d' c' : α) (k : ℕ)
    (hc : c ∉ A) (_hd : d ∈ B \ A) (hdc : d ≤ c)
    (hrank : ((B \ A).filter (fun y => y ≤ d)).card = k)
    (hc' : c' ∉ hammersleySink A)
    (heq : hammersleySink (insert c A) = insert c' (hammersleySink A))
    (hd' : d' ∈ B \ hammersleySink A)
    (hrank' : ((B \ hammersleySink A).filter (fun y => y ≤ d')).card = k + 1) :
    d' ≤ c' := by
  classical
  obtain ⟨hcc, hcountA⟩ := hammersleySink_isolated_filter_count A c c' hc hc' heq
  have hdc' := hdc.trans hcc
  have hsub : hammersleySink A ⊆ B := (hammersleySink_subset A).trans hAB
  have hgap : ((B \ hammersleySink A).filter (fun y => y ≤ c')).card =
      ((B \ A).filter (fun y => y ≤ c')).card + 1 := by
    rw [Finset.card_filter_sdiff_eq_sub _ _ hsub, Finset.card_filter_sdiff_eq_sub _ _ hAB]
    have hle := Finset.card_le_card (Finset.filter_subset_filter (fun y => y ≤ c') hAB)
    omega
  have hlarge : k ≤ ((B \ A).filter (fun y => y ≤ c')).card := by
    rw [← hrank]
    apply Finset.card_le_card
    intro y hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
      (Finset.mem_filter.mp hy).2.trans hdc'⟩
  by_contra hn
  have hlt := Finset.card_filter_lt_of_mem (B \ hammersleySink A) hd' (lt_of_not_ge hn)
  rw [hrank', hgap] at hlt
  omega

end ParetoPeeling
