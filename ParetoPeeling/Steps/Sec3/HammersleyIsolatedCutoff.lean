import ParetoPeeling.Steps.Sec3.HammersleyEventWindowCount

/-! # Cutoff consistency for an isolated particle

Once a finite cutoff contains a surviving isolated discrepancy, larger
cutoffs contain the same discrepancy.
-/

open Set
namespace ParetoPeeling

/-- Adding one point preserves left local finiteness. -/
theorem HammersleyLeftFinite.insert {α : Type} [LinearOrder α]
    {A : Set α} (hA : HammersleyLeftFinite A) (x : α) : HammersleyLeftFinite (insert x A) := by
  intro r
  apply ((hA r).insert x).subset
  intro y hy
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_Iic] at hy ⊢
  rcases hy with ⟨rfl | hyA, hyr⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hyA, hyr⟩

/-- At a cutoff containing the inserted point, a source truncation commutes
with insertion. -/
theorem HammersleyLeftFinite.insert_toFinset {α : Type} [LinearOrder α]
    {A : Set α} (hA : HammersleyLeftFinite A) (x r : α) (hxr : x ≤ r) :
    ((HammersleyLeftFinite.insert hA x) r).toFinset = Insert.insert x (hA r).toFinset := by
  classical
  ext y
  simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_Iic, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hy, hyr⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hyr⟩
  · rintro (rfl | ⟨hy, hyr⟩)
    · exact ⟨Or.inl rfl, hxr⟩
    · exact ⟨Or.inr hy, hyr⟩

/-- A surviving isolated discrepancy at one cutoff is the same at every
larger cutoff with a fresh augmented evolution. -/
theorem hammersleyCoupledCloudLower_isolated_consistent
    (A : Set ℝ) (hA : HammersleyLeftFinite A)
    (E : Set (ℝ × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    (r s c : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hfresh : HammersleySinkEventsFresh (insert 0 (hA s).toFinset)
      ((hammersleyCoupledCloudEvents E hE hties s).map HammersleyCoupledEvent.lower))
    (hc : c ∉ hammersleyCoupledCloudLower A hA E hE hties r)
    (heq : hammersleyCoupledCloudLower (insert 0 A) (HammersleyLeftFinite.insert hA 0) E hE hties r =
      insert c (hammersleyCoupledCloudLower A hA E hE hties r)) :
    c ∉ hammersleyCoupledCloudLower A hA E hE hties s ∧
      hammersleyCoupledCloudLower (insert 0 A) (HammersleyLeftFinite.insert hA 0) E hE hties s =
        insert c (hammersleyCoupledCloudLower A hA E hE hties s) := by
  classical
  let As := hammersleyCoupledCloudLower A hA E hE hties s
  let Cs := hammersleyCoupledCloudLower (insert 0 A) (HammersleyLeftFinite.insert hA 0) E hE hties s
  let Ar := hammersleyCoupledCloudLower A hA E hE hties r
  let Cr := hammersleyCoupledCloudLower (insert 0 A) (HammersleyLeftFinite.insert hA 0) E hE hties r
  have hCfilter : Cs.filter (fun x => x ≤ r) = Cr :=
    hammersleyCoupledCloudLower_filter (insert 0 A) (HammersleyLeftFinite.insert hA 0) E hE hties hr hrs
  have hAfilter : As.filter (fun x => x ≤ r) = Ar :=
    hammersleyCoupledCloudLower_filter A hA E hE hties hr hrs
  have hcCr : c ∈ Cr := by
    change c ∈ hammersleyCoupledCloudLower (insert 0 A) (HammersleyLeftFinite.insert hA 0) E hE hties r
    rw [heq]
    exact Finset.mem_insert_self _ _
  have hcr : c ≤ r := hammersleyCoupledCloudLower_le (insert 0 A) (HammersleyLeftFinite.insert hA 0) E hE hties r c hcCr
  have hcCs : c ∈ Cs := (Finset.mem_filter.mp (hCfilter ▸ hcCr)).1
  have hcAs : c ∉ As := by
    intro h
    apply hc
    change c ∈ Ar
    rw [← hAfilter]
    exact Finset.mem_filter.mpr ⟨h, hcr⟩
  have hss : 0 ≤ s := hr.trans hrs
  have hsingle : Cs = As ∨ ∃ c', c' ∉ As ∧ Cs = insert c' As := by
    have h := hammersleySinkEvolve_single_discrepancy (Finset.subset_insert 0 (hA s).toFinset)
      (Finset.card_insert_le 0 (hA s).toFinset)
      ((hammersleyCoupledCloudEvents E hE hties s).map HammersleyCoupledEvent.lower) hfresh
    simpa only [Cs, As, hammersleyCoupledCloudLower, HammersleyLeftFinite.insert_toFinset hA 0 s hss] using h
  rcases hsingle with hs | ⟨c', hc', hs⟩
  · exact (hcAs (hs ▸ hcCs)).elim
  · have he : c = c' := by
      rw [hs] at hcCs
      exact (Finset.mem_insert.mp hcCs).resolve_right hcAs
    exact ⟨hcAs, by simpa only [← he] using hs⟩

end ParetoPeeling
