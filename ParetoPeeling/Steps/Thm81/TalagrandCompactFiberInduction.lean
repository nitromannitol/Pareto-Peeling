import ParetoPeeling.Steps.Thm81.TalagrandCompactNullFiber

/-! # Fiberwise compact-event induction

The compact-event induction hypothesis gives the required moment bound
for every fiber, including null sections.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- The compact-event induction hypothesis yields the moment bound on a
single fiber with positive projection probability. -/
theorem compact_fiber_moment_bound_of_induction
    {n : ℕ} {α : Fin (n + 1) → Type}
    [∀ i, TopologicalSpace (α i)] [∀ i, CompactSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] [OpensMeasurableSpace (∀ i, α i)]
    [MeasurableSpace (∀ i : Fin n, α i.succ)]
    [OpensMeasurableSpace (∀ i : Fin n, α i.succ)]
    (μ : Measure (∀ i : Fin n, α i.succ)) [IsProbabilityMeasure μ]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty) (y : α 0)
    (hcons : Measurable (fun x : ∀ i : Fin n, α i.succ => Fin.cons y x))
    (hp : 0 < (μ (Fin.tail '' A)).toReal)
    (hind : ∀ K : Set (∀ i : Fin n, α i.succ), IsCompact K → K.Nonempty →
      Integrable (fun x => Real.exp ((talagrandConvexDistance K x) ^ 2 / 4)) μ ∧
        (μ K).toReal * (∫ x, Real.exp ((talagrandConvexDistance K x) ^ 2 / 4) ∂μ) ≤ 1) :
    Integrable (fun x => Real.exp ((talagrandConvexDistance A (Fin.cons y x)) ^ 2 / 4)) μ ∧
      (∫ x, Real.exp ((talagrandConvexDistance A (Fin.cons y x)) ^ 2 / 4) ∂μ) ≤
        (2 - (μ {z | Fin.cons y z ∈ A}).toReal / (μ (Fin.tail '' A)).toReal) /
          (μ (Fin.tail '' A)).toReal := by
  let S : Set (∀ i : Fin n, α i.succ) := {z | Fin.cons y z ∈ A}
  let B : Set (∀ i : Fin n, α i.succ) := Fin.tail '' A
  let p := (μ B).toReal
  let q := (μ S).toReal
  have hp' : 0 < p := hp
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hsub : S ⊆ B := by
    intro x hx
    exact ⟨Fin.cons y x, hx, by simp⟩
  have hqle : q ≤ p :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hB : IsCompact B := isCompact_fin_tail_image A hA
  have hBne : B.Nonempty := hne.image Fin.tail
  have hBG := hind B hB hBne
  have hG : Integrable (fun x => Real.exp ((talagrandConvexDistance B x) ^ 2 / 4)) μ ∧
      (∫ x, Real.exp ((talagrandConvexDistance B x) ^ 2 / 4) ∂μ) ≤ p⁻¹ := by
    refine ⟨hBG.1, ?_⟩
    have hprod : p * (∫ x, Real.exp ((talagrandConvexDistance B x) ^ 2 / 4) ∂μ) ≤ 1 :=
      hBG.2
    have h : (∫ x, Real.exp ((talagrandConvexDistance B x) ^ 2 / 4) ∂μ) ≤ 1 / p :=
      (le_div_iff₀ hp').2 (by nlinarith [hprod])
    simpa only [one_div] using h
  by_cases hq : 0 < q
  · have hSne : S.Nonempty := by
      by_contra hs
      have hz : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
      have : q = 0 := by simp [q, hz]
      linarith
    have hS : IsCompact S := isCompact_fin_cons_section A hA y
    have hSF := hind S hS hSne
    have hr : 0 < q / p := div_pos hq hp'
    have hr1 : q / p ≤ 1 := (div_le_one hp').2 hqle
    have hpq : p * (q / p) = q := by
      rw [mul_comm, div_mul_cancel₀ q (ne_of_gt hp')]
    have hF : Integrable (fun x => Real.exp ((talagrandConvexDistance S x) ^ 2 / 4)) μ ∧
        (∫ x, Real.exp ((talagrandConvexDistance S x) ^ 2 / 4) ∂μ) ≤ (p * (q / p))⁻¹ := by
      refine ⟨hSF.1, ?_⟩
      have hprod : q * (∫ x, Real.exp ((talagrandConvexDistance S x) ^ 2 / 4) ∂μ) ≤ 1 :=
        hSF.2
      have h : (∫ x, Real.exp ((talagrandConvexDistance S x) ^ 2 / 4) ∂μ) ≤ 1 / q :=
        (le_div_iff₀ hq).2 (by nlinarith [hprod])
      simpa only [hpq, one_div] using h
    have hfinal := compact_positive_fiber_moment_bound μ A hA y hSne hcons
      p (q / p) hp' hr hr1 hF hG
    exact hfinal
  · have hz : q = 0 := le_antisymm (le_of_not_gt hq) hq0
    have hfinal := compact_projection_fiber_moment_bound μ A hA hne y hcons p hp' hG
    have htarget : (2 - (μ {z | Fin.cons y z ∈ A}).toReal /
        (μ (Fin.tail '' A)).toReal) / (μ (Fin.tail '' A)).toReal = 2 / p := by
      change (2 - q / p) / p = 2 / p
      rw [hz]
      simp
    rw [htarget]
    exact hfinal

end ParetoPeeling.HigherDim
