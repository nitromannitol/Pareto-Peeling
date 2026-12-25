import ParetoPeeling.Steps.Sec3.HammersleyFluxSign

/-! # Conservation of discrepancy flux

Partitioning the differences of two nested particle configurations into
positive and negative discrepancies expresses the signed flux in terms of
particle counts and the number of negative discrepancies.
-/

namespace ParetoPeeling

/-- The signed discrepancy flux equals the count difference on the left ray
minus the total number of negative discrepancies. -/
theorem hammersleyDiscrepancyFlux_eq_count_difference
    {α : Type} [LinearOrder α] (A B positive negative : Finset α) (x : α)
    (hAB : A ⊆ B) (hdisj : Disjoint positive negative)
    (hpart : positive ∪ negative = B \ A) :
    hammersleyDiscrepancyFlux positive negative x =
      ((B.filter (fun y => y ≤ x)).card : ℤ) -
        ((A.filter (fun y => y ≤ x)).card : ℤ) - (negative.card : ℤ) := by
  classical
  have hsub : A.filter (fun y => y ≤ x) ⊆ B.filter (fun y => y ≤ x) :=
    Finset.filter_subset_filter _ hAB
  have hdiff : (B.filter (fun y => y ≤ x)) \ (A.filter (fun y => y ≤ x)) =
      (B \ A).filter (fun y => y ≤ x) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hdiff, ← hpart, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)] at hcard
  have hneg := Finset.card_filter_add_card_filter_not (s := negative) (fun y => y ≤ x)
  simp only [not_le] at hneg
  unfold hammersleyDiscrepancyFlux
  omega

/-- The `i`th point of a finite ordered set has exactly `i+1` points at
or to its left. -/
theorem card_filter_le_orderEmbOfFin {α : Type} [LinearOrder α]
    (D : Finset α) (i : Fin D.card) :
    (D.filter (fun y => y ≤ D.orderEmbOfFin rfl i)).card = (i : ℕ) + 1 := by
  classical
  let e := D.orderEmbOfFin rfl
  have hD : Finset.univ.image e = D := Finset.image_orderEmbOfFin_univ D rfl
  change (D.filter (fun y => y ≤ e i)).card = (i : ℕ) + 1
  have heq : D.filter (fun y => y ≤ e i) = (Finset.univ.image e).filter (fun y => y ≤ e i) :=
    congrArg (Finset.filter (fun y => y ≤ e i)) hD.symm
  rw [heq, Finset.filter_image, Finset.card_image_iff.mpr e.injective.injOn]
  have hfilter : (Finset.univ.filter (fun j : Fin D.card => e j ≤ e i)) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    exact e.le_iff_le
  rw [hfilter, Fin.card_Iic]

/-- Every nonzero rank within a finite ordered set is attained by a point
having exactly that many points at or to its left. -/
theorem exists_point_of_finset_rank {α : Type} [LinearOrder α]
    (D : Finset α) (k : ℕ) (hk : 0 < k) (hkD : k ≤ D.card) :
    ∃ d ∈ D, (D.filter (fun y => y ≤ d)).card = k := by
  let i : Fin D.card := ⟨k - 1, by omega⟩
  refine ⟨D.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem D rfl i, ?_⟩
  rw [card_filter_le_orderEmbOfFin]
  change k - 1 + 1 = k
  omega

/-- If the number of negative discrepancies is a nonzero available rank,
the corresponding particle partitions the discrepancies and realizes the
signed flux at every spatial cutoff. -/
theorem exists_ranked_discrepancy_flux {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (k : ℕ) (hk : 0 < k) (hkD : k ≤ (B \ A).card) :
    ∃ d ∈ B \ A, ((B \ A).filter (fun y => y ≤ d)).card = k ∧
      ∀ x, hammersleyDiscrepancyFlux ((B \ A).filter (fun y => d < y))
        ((B \ A).filter (fun y => y ≤ d)) x =
          ((B.filter (fun y => y ≤ x)).card : ℤ) -
            ((A.filter (fun y => y ≤ x)).card : ℤ) - k := by
  classical
  obtain ⟨d, hd, hrank⟩ := exists_point_of_finset_rank (B \ A) k hk hkD
  refine ⟨d, hd, hrank, fun x => ?_⟩
  have hdisj : Disjoint ((B \ A).filter (fun y => d < y))
      ((B \ A).filter (fun y => y ≤ d)) := by
    apply Finset.disjoint_left.mpr
    intro y hy1 hy2
    exact (not_lt_of_ge (Finset.mem_filter.mp hy2).2) (Finset.mem_filter.mp hy1).2
  have hpart : ((B \ A).filter (fun y => d < y)) ∪
      ((B \ A).filter (fun y => y ≤ d)) = B \ A := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases lt_or_ge d y with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
  rw [hammersleyDiscrepancyFlux_eq_count_difference A B _ _ x hAB hdisj hpart, hrank]

/-- Splitting discrepancies at a marked location expresses their signed flux
using only the two configurations and the number at or to the left of the mark. -/
theorem hammersley_cut_discrepancy_flux {α : Type} [LinearOrder α]
    (A B : Finset α) (hAB : A ⊆ B) (d x : α) :
    hammersleyDiscrepancyFlux ((B \ A).filter (fun y => d < y))
      ((B \ A).filter (fun y => y ≤ d)) x =
      ((B.filter (fun y => y ≤ x)).card : ℤ) -
        ((A.filter (fun y => y ≤ x)).card : ℤ) -
        (((B \ A).filter (fun y => y ≤ d)).card : ℤ) := by
  classical
  have hdisj : Disjoint ((B \ A).filter (fun y => d < y))
      ((B \ A).filter (fun y => y ≤ d)) := by
    apply Finset.disjoint_left.mpr
    intro y hy1 hy2
    exact (not_lt_of_ge (Finset.mem_filter.mp hy2).2) (Finset.mem_filter.mp hy1).2
  have hpart : ((B \ A).filter (fun y => d < y)) ∪
      ((B \ A).filter (fun y => y ≤ d)) = B \ A := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases lt_or_ge d y with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
  exact hammersleyDiscrepancyFlux_eq_count_difference A B _ _ x hAB hdisj hpart

end ParetoPeeling
