import ParetoPeeling.Steps.Thm81.TalagrandFiniteProduct

/-! # Reindexing convex distance

Finite coordinate equivalences preserve the weighted disagreement geometry
and transport convex-distance tail bounds.
-/

open MeasureTheory Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- Convex distance cannot decrease when the coordinates of a product are
reindexed by an equivalence. -/
theorem talagrandConvexDistance_le_reindex
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    (e : κ ≃ ι) (A : Set (∀ i, α i)) (hne : A.Nonempty)
    (x : ∀ j, α (e j)) :
    talagrandConvexDistance A (Equiv.piCongrLeft α e x) ≤
      talagrandConvexDistance ((Equiv.piCongrLeft α e) ⁻¹' A) x := by
  classical
  let E := Equiv.piCongrLeft α e
  let A' := E ⁻¹' A
  have hA' : A'.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨E.symm y, by simpa [A'] using hy⟩
  unfold talagrandConvexDistance at ⊢
  apply csSup_le
  · obtain ⟨y, hy⟩ := hne
    refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
    · intro i
      exact le_rfl
    · simp
    · simp [Set.Nonempty.image_const ⟨y, hy⟩]
  · rintro t ⟨w, hw, hn, rfl⟩
    let w' : κ → ℝ := fun j => w (e j)
    have hw' : ∀ j, 0 ≤ w' j := fun j => hw (e j)
    have hn' : ∑ j, (w' j)^2 ≤ 1 := by
      change (∑ j, (w (e j)) ^ 2) ≤ 1
      exact (e.sum_comp (fun i => w i ^ 2)).le.trans hn
    apply le_talagrandConvexDistance_of_weight A' hA' x w' hw' hn'
    intro y hy
    have hb : BddBelow ((fun z : ∀ i, α i =>
        ∑ i, if E x i ≠ z i then w i else 0) '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact Finset.sum_nonneg fun i hi => by split <;> simp_all
    calc
      _ ≤ ∑ i, if E x i ≠ E y i then w i else 0 := csInf_le hb ⟨E y, hy, rfl⟩
      _ = ∑ j, if x j ≠ y j then w' j else 0 := by
        rw [← e.sum_comp]
        simp only [E, Equiv.piCongrLeft_apply_apply, w']

/-- Talagrand's convex-distance concentration inequality for arbitrary finite
products, following Talagrand 1995, Theorem 4.1.1 and its induction proof. -/
theorem talagrandProductConcentrationInput_holds : TalagrandProductConcentrationInput := by
  classical
  intro ι _ _ α _ _ μ _ A hA hne r hr
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft α e
  let ν : ∀ j : Fin (Fintype.card ι), Measure (α (e j)) := fun j => μ (e j)
  let A' := E ⁻¹' A
  have hA'm : MeasurableSet A' := hA.preimage E.measurable
  have hA'n : A'.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨E.symm x, by simpa [A'] using hx⟩
  have he_measure (S : Set (∀ i, α i)) :
      Measure.pi ν (E ⁻¹' S) = Measure.pi μ S := by
    rw [← (measurePreserving_piCongrLeft μ e).map_eq, E.map_apply]
  let T : Set (∀ i, α i) := {x | r ≤ talagrandConvexDistance A x}
  let T' : Set (∀ j, α (e j)) := {x | r ≤ talagrandConvexDistance A' x}
  have hsub : E ⁻¹' T ⊆ T' := by
    intro x hx
    exact hx.trans (talagrandConvexDistance_le_reindex e A hne x)
  have hmeasure : Measure.pi μ T ≤ Measure.pi ν T' := by
    rw [← he_measure T]
    exact measure_mono hsub
  have hreal : (Measure.pi μ T).toReal ≤ (Measure.pi ν T').toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) hmeasure
  have hbound := talagrand_tail_fin (fun j => α (e j)) ν A' hA'm hA'n r hr
  change (Measure.pi ν A').toReal * (Measure.pi ν T').toReal ≤ _ at hbound
  rw [he_measure A] at hbound
  exact (mul_le_mul_of_nonneg_left hreal ENNReal.toReal_nonneg).trans hbound

end ParetoPeeling.HigherDim
