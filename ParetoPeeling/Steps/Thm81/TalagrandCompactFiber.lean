import ParetoPeeling.Steps.Thm81.TalagrandInductionSquared
import ParetoPeeling.Steps.Thm81.TalagrandCompactSections
import ParetoPeeling.Steps.Thm81.TalagrandCompactMomentMap
import ParetoPeeling.Steps.Thm81.TalagrandMixedMoment
import ParetoPeeling.Steps.Thm81.TalagrandFiberStep

/-! # Positive compact-fiber moment bound

The geometric section estimate, compact moments and interpolation yield
the positive-fiber step of the product induction.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- The positive-fiber moment bound for a compact product event, given
the endpoint bounds supplied by the induction hypothesis. -/
theorem compact_positive_fiber_moment_bound
    {n : ℕ} {α : Fin (n + 1) → Type}
    [∀ i, TopologicalSpace (α i)] [∀ i, CompactSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] [OpensMeasurableSpace (∀ i, α i)]
    [MeasurableSpace (∀ i : Fin n, α i.succ)]
    [OpensMeasurableSpace (∀ i : Fin n, α i.succ)]
    (μ : Measure (∀ i : Fin n, α i.succ)) [IsProbabilityMeasure μ]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (y : α 0)
    (hsec : {z | Fin.cons y z ∈ A}.Nonempty)
    (hcons : Measurable (fun x : ∀ i : Fin n, α i.succ => Fin.cons y x))
    (p r : ℝ) (hp : 0 < p) (hr : 0 < r) (hr1 : r ≤ 1)
    (hF : Integrable (fun x => Real.exp
        ((talagrandConvexDistance {z | Fin.cons y z ∈ A} x) ^ 2 / 4)) μ ∧
      (∫ x, Real.exp ((talagrandConvexDistance {z | Fin.cons y z ∈ A} x) ^ 2 / 4) ∂μ) ≤
        (p * r)⁻¹)
    (hG : Integrable (fun x => Real.exp
        ((talagrandConvexDistance (Fin.tail '' A) x) ^ 2 / 4)) μ ∧
      (∫ x, Real.exp ((talagrandConvexDistance (Fin.tail '' A) x) ^ 2 / 4) ∂μ) ≤ p⁻¹) :
    Integrable (fun x => Real.exp ((talagrandConvexDistance A (Fin.cons y x)) ^ 2 / 4)) μ ∧
      (∫ x, Real.exp ((talagrandConvexDistance A (Fin.cons y x)) ^ 2 / 4) ∂μ) ≤
        (2 - r) / p := by
  let S := {z | Fin.cons y z ∈ A}
  let B := Fin.tail '' A
  let f : (∀ i : Fin n, α i.succ) → ℝ := fun x => (talagrandConvexDistance S x) ^ 2 / 4
  let g : (∀ i : Fin n, α i.succ) → ℝ := fun x => (talagrandConvexDistance B x) ^ 2 / 4
  let h : (∀ i : Fin n, α i.succ) → ℝ :=
    fun x => (talagrandConvexDistance A (Fin.cons y x)) ^ 2 / 4
  have hAne : A.Nonempty := by
    obtain ⟨z, hz⟩ := hsec
    exact ⟨Fin.cons y z, hz⟩
  have hS : IsCompact S := isCompact_fin_cons_section A hA y
  have hB : IsCompact B := isCompact_fin_tail_image A hA
  have hBne : B.Nonempty := hAne.image Fin.tail
  have hfM : Measurable f :=
    ((measurable_talagrandConvexDistance_of_compact S hS hsec).pow_const 2).div_const 4
  have hgM : Measurable g :=
    ((measurable_talagrandConvexDistance_of_compact B hB hBne).pow_const 2).div_const 4
  have hFpos : 0 < ∫ x, Real.exp (f x) ∂μ := by
    have h := (integrable_and_one_le_integral_exp_talagrandConvexDistance_sq μ S hS hsec).2
    change 1 ≤ ∫ x, Real.exp (f x) ∂μ at h
    linarith
  have hGpos : 0 < ∫ x, Real.exp (g x) ∂μ := by
    have h := (integrable_and_one_le_integral_exp_talagrandConvexDistance_sq μ B hB hBne).2
    change 1 ≤ ∫ x, Real.exp (g x) ∂μ at h
    linarith
  have hh := (integrable_and_one_le_mapped_compact_moment μ
    (fun x : ∀ i : Fin n, α i.succ => Fin.cons y x) hcons A hA hAne).1
  have hmix : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x => Real.exp (θ * f x + (1 - θ) * g x)) μ := by
    intro θ hθ
    exact integrable_exp_weighted μ f g θ hθ.1 hθ.2 hfM hgM hF.1 hG.1
  have hpoint : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      h x ≤ (1 - θ) ^ 2 / 4 + θ * f x + (1 - θ) * g x := by
    intro θ hθ x
    have hgeom := talagrandConvexDistance_cons_sq_le A x y hsec θ hθ.1 hθ.2
    dsimp [f, g, h, S, B]
    nlinarith
  refine ⟨hh, ?_⟩
  exact integral_exp_le_of_positive_fiber μ f g h p r hp hr hr1
    hF.1 hG.1 hh hmix hFpos hGpos hF.2 hG.2 hpoint

end ParetoPeeling.HigherDim
