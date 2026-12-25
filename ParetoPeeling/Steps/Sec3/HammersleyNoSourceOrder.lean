import ParetoPeeling.Steps.Sec3.HammersleyIsolatedVelocity
import ParetoPeeling.Steps.Sec3.HammersleySecondClassMotion

/-! # Order under removal of sources

A discrepancy inserted to the left of a stationary configuration stays to
the left of discrepancies caused by removing its initial particles.
-/

namespace ParetoPeeling

/-- If an update removes an existing particle, it is the first particle to
the right of the update. -/
theorem hammersleyUpdate_removed_first {α : Type} [LinearOrder α]
    (A : Finset α) (x a : α) (ha : a ∈ A) (hnot : a ∉ hammersleyUpdate A x) :
    x < a ∧ ∀ b ∈ A, x < b → a ≤ b := by
  classical
  let R := A.filter (fun y => x < y)
  by_cases hR : R.Nonempty
  · have heq : hammersleyUpdate A x = insert x (A.erase (R.min' hR)) := by
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
      rw [dif_pos hR]
    have haeq : a = R.min' hR := by
      by_contra hn
      apply hnot
      rw [heq]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn, ha⟩)
    refine ⟨?_, ?_⟩
    · rw [haeq]
      exact (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
    · intro b hb hxb
      rw [haeq]
      exact Finset.min'_le R b (Finset.mem_filter.mpr ⟨hb, hxb⟩)
  · have heq : hammersleyUpdate A x = insert x A := by
      change (if h : R.Nonempty then insert x (A.erase (R.min' h)) else insert x A) = _
      rw [dif_neg hR]
    exact (hnot (heq ▸ Finset.mem_insert_of_mem ha)).elim

/-- A fresh shared event preserves equality of nested configurations on a
left ray. -/
theorem HammersleySinkEvent.no_discrepancy_below {α : Type} [LinearOrder α]
    (e : HammersleySinkEvent α) (A B : Finset α) (hAB : A ⊆ B) (r : α)
    (hfresh : match e with | .update x => x ∉ B | .sink => True)
    (hzero : ∀ y ∈ B \ A, ¬ y ≤ r) :
    ∀ y ∈ e.apply B \ e.apply A, ¬ y ≤ r := by
  classical
  have hpre : ((B \ A).filter (fun y => y ≤ r)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hzero y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  have hsub : e.apply A ⊆ e.apply B := by
    cases e with
    | update x => exact hammersleyUpdate_mono hAB x
    | sink => exact hammersleySink_mono hAB
  have hgap := e.card_filter_gap_le hAB r hfresh
  rw [← Finset.card_filter_sdiff_eq_sub _ _ hsub,
    ← Finset.card_filter_sdiff_eq_sub _ _ hAB, hpre] at hgap
  have hpost : ((e.apply B \ e.apply A).filter (fun y => y ≤ r)).card = 0 := by omega
  intro y hy hyr
  have hp : 0 < ((e.apply B \ e.apply A).filter (fun y => y ≤ r)).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hyr⟩⟩
  omega

/-- If an isolated discrepancy moves strictly right under a shared update,
the update removes its new location as the first ordinary successor. -/
theorem hammersleyUpdate_isolated_moves_right {α : Type} [LinearOrder α]
    (B : Finset α) (x c c' : α) (_hc : c ∉ B) (hcc : c < c')
    (hc' : c' ∉ hammersleyUpdate B x)
    (heq : hammersleyUpdate (insert c B) x = insert c' (hammersleyUpdate B x)) :
    x < c ∧ c' ∈ B ∧ x < c' ∧ ∀ y ∈ B, x < y → c' ≤ y := by
  classical
  have hxc : x < c := by
    by_contra hn
    have h := hammersleyUpdate_insert_discrepancy_of_le B c x (le_of_not_gt hn)
    rw [heq] at h
    have hm : c' ∈ insert c (hammersleyUpdate B x) := by
      rw [← h]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with he | he
    · exact (ne_of_lt hcc) he.symm
    · exact hc' he
  have hc'C : c' ∈ hammersleyUpdate (insert c B) x := by rw [heq]; exact Finset.mem_insert_self _ _
  have hc'B : c' ∈ B := by
    have hmem := hammersleyUpdate_subset_insert (insert c B) x hc'C
    rcases Finset.mem_insert.mp hmem with he | he
    · exact (hc' (he ▸ mem_hammersleyUpdate B x)).elim
    · rcases Finset.mem_insert.mp he with he | he
      · exact ((ne_of_lt hcc) he.symm).elim
      · exact he
  have hfirst := hammersleyUpdate_removed_first B x c' hc'B hc'
  exact ⟨hxc, hc'B, hfirst.1, hfirst.2⟩

/-- A fresh shared update preserves the order between an isolated particle
and all discrepancies caused by removing initial particles. -/
theorem hammersleyUpdate_noSource_order {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (x c c' : α) (hc : c ∉ B) (hx : x ∉ B)
    (horder : ∀ y ∈ B \ A, c ≤ y)
    (hc' : c' ∉ hammersleyUpdate B x)
    (heq : hammersleyUpdate (insert c B) x = insert c' (hammersleyUpdate B x)) :
    ∀ y ∈ hammersleyUpdate B x \ hammersleyUpdate A x, c' ≤ y := by
  classical
  have hcc : c ≤ c' := by
    apply hammersleySinkEvolve_discrepancy_le B c [.update x] c'
    · exact hc'
    · exact heq
  by_cases he : c = c'
  · subst c'
    have hzero : ∀ y ∈ B \ A, ¬ y ≤ c := by
      intro y hy hyc
      have hcy := horder y hy
      have hyc' : y = c := le_antisymm hyc hcy
      exact hc (hyc' ▸ (Finset.mem_sdiff.mp hy).1)
    have hnew := HammersleySinkEvent.no_discrepancy_below (.update x) A B hAB c hx hzero
    intro y hy
    exact le_of_not_gt (fun hyc => hnew y hy hyc.le)
  · have hlt : c < c' := lt_of_le_of_ne hcc he
    obtain ⟨hxc, _, _, hfirst⟩ := hammersleyUpdate_isolated_moves_right B x c c' hc hlt hc' heq
    intro y hy
    by_contra hn
    have hyc' : y < c' := lt_of_not_ge hn
    have hyB' := (Finset.mem_sdiff.mp hy).1
    have hyA' := (Finset.mem_sdiff.mp hy).2
    have hyB : y ∈ B := by
      rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert B x hyB') with hyx | hyB
      · exact (hyA' (hyx ▸ mem_hammersleyUpdate A x)).elim
      · exact hyB
    have hyx : y ≤ x := by
      by_contra h
      exact (not_le_of_gt hyc') (hfirst y hyB (lt_of_not_ge h))
    have hyc : y < c := hyx.trans_lt hxc
    have hyA : y ∈ A := by
      by_contra hyA
      exact (not_le_of_gt hyc) (horder y (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩))
    apply hyA'
    have hmem : y ∈ (hammersleyUpdate A x).filter (fun z => z ≤ x) := by
      rw [hammersleyUpdate_filter_le_self]
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyA, hyx⟩)
    exact (Finset.mem_filter.mp hmem).1

/-- A shared sink preserves the order between an isolated particle and
discrepancies caused by removing initial particles. -/
theorem hammersleySink_noSource_order {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (c c' : α) (hc : c ∉ B)
    (horder : ∀ y ∈ B \ A, c ≤ y)
    (hc' : c' ∉ hammersleySink B)
    (heq : hammersleySink (insert c B) = insert c' (hammersleySink B)) :
    ∀ y ∈ hammersleySink B \ hammersleySink A, c' ≤ y := by
  classical
  have hcc : c ≤ c' := by
    apply hammersleySinkEvolve_discrepancy_le B c [.sink] c'
    · exact hc'
    · exact heq
  by_cases he : c = c'
  · subst c'
    have hzero : ∀ y ∈ B \ A, ¬ y ≤ c := by
      intro y hy hyc
      have hcy := horder y hy
      have hyc' : y = c := le_antisymm hyc hcy
      exact hc (hyc' ▸ (Finset.mem_sdiff.mp hy).1)
    have hnew := HammersleySinkEvent.no_discrepancy_below .sink A B hAB c trivial hzero
    intro y hy
    exact le_of_not_gt (fun hyc => hnew y hy hyc.le)
  · have hc'C : c' ∈ hammersleySink (insert c B) := by rw [heq]; exact Finset.mem_insert_self _ _
    have hc'B : c' ∈ B := by
      rcases Finset.mem_insert.mp (hammersleySink_subset _ hc'C) with h | h
      · exact (he h.symm).elim
      · exact h
    have hB : B.Nonempty := ⟨c', hc'B⟩
    have hmin : c' = B.min' hB := by
      by_contra h
      apply hc'
      change c' ∈ if h : B.Nonempty then B.erase (B.min' h) else B
      rw [dif_pos hB]
      exact Finset.mem_erase.mpr ⟨h, hc'B⟩
    intro y hy
    have hyB := hammersleySink_subset B (Finset.mem_sdiff.mp hy).1
    rw [hmin]
    exact Finset.min'_le B y hyB

/-- Along a fresh finite evolution, an isolated particle remains to the
left of all discrepancies caused by omitting initial particles. -/
theorem hammersleySinkEvolve_noSource_order {α : Type} [LinearOrder α]
    (events : List (HammersleySinkEvent α)) (A B : Finset α) (hAB : A ⊆ B)
    (c c' : α) (hc : c ∉ B) (horder : ∀ y ∈ B \ A, c ≤ y)
    (hf : HammersleySinkEventsFresh (insert c B) events)
    (hc' : c' ∉ hammersleySinkEvolve B events)
    (heq : hammersleySinkEvolve (insert c B) events = insert c' (hammersleySinkEvolve B events)) :
    ∀ y ∈ hammersleySinkEvolve B events \ hammersleySinkEvolve A events, c' ≤ y := by
  classical
  induction events generalizing A B c with
  | nil =>
    simp only [hammersleySinkEvolve, List.foldl_nil] at hc' heq ⊢
    have hcc : c = c' := by
      have hmem : c' ∈ insert c B := by rw [heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h.symm
      · exact (hc' h).elim
    simpa only [← hcc] using horder
  | cons e es ih =>
    have hneq : e.apply (insert c B) ≠ e.apply B := by
      intro h
      change c' ∉ hammersleySinkEvolve (e.apply B) es at hc'
      change hammersleySinkEvolve (e.apply (insert c B)) es =
        insert c' (hammersleySinkEvolve (e.apply B) es) at heq
      rw [h] at heq
      exact hc' (heq ▸ Finset.mem_insert_self _ _)
    have hsingle : e.apply (insert c B) = e.apply B ∨
        ∃ d, d ∉ e.apply B ∧ e.apply (insert c B) = insert d (e.apply B) := by
      have h := hammersleySinkEvolve_single_discrepancy (Finset.subset_insert c B)
        (Finset.card_insert_le c B) [e] (by cases e <;> simp_all [HammersleySinkEventsFresh])
      simpa only [hammersleySinkEvolve, List.foldl_cons, List.foldl_nil] using h
    obtain ⟨d, hd, heq₁⟩ := hsingle.resolve_left hneq
    cases e with
    | update x =>
      change hammersleyUpdate (insert c B) x = insert d (hammersleyUpdate B x) at heq₁
      change c' ∉ hammersleySinkEvolve (hammersleyUpdate B x) es at hc'
      change hammersleySinkEvolve (hammersleyUpdate (insert c B) x) es =
        insert c' (hammersleySinkEvolve (hammersleyUpdate B x) es) at heq
      rw [heq₁] at heq
      have hx : x ∉ B := fun hx => hf.1 (Finset.mem_insert_of_mem hx)
      have horder' := hammersleyUpdate_noSource_order A B hAB x c d hc hx horder hd heq₁
      have htail : HammersleySinkEventsFresh (insert d (hammersleyUpdate B x)) es := by
        rw [← heq₁]
        exact hf.2
      exact ih (hammersleyUpdate A x) (hammersleyUpdate B x) (hammersleyUpdate_mono hAB x)
        d hd horder' htail hc' heq
    | sink =>
      change hammersleySink (insert c B) = insert d (hammersleySink B) at heq₁
      change c' ∉ hammersleySinkEvolve (hammersleySink B) es at hc'
      change hammersleySinkEvolve (hammersleySink (insert c B)) es =
        insert c' (hammersleySinkEvolve (hammersleySink B) es) at heq
      rw [heq₁] at heq
      have horder' := hammersleySink_noSource_order A B hAB c d hc horder hd heq₁
      have htail : HammersleySinkEventsFresh (insert d (hammersleySink B)) es := by
        rw [← heq₁]
        exact hf
      exact ih (hammersleySink A) (hammersleySink B) (hammersleySink_mono hAB)
        d hd horder' htail hc' heq

end ParetoPeeling
