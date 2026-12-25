import ParetoPeeling.Steps.Thm81.TalagrandCompactFiber
import ParetoPeeling.Steps.Thm81.TalagrandMomentAssembly

/-! # Compact projection-fiber moment bound

The projection geometry controls a fiber moment even when its section
is empty or has zero probability.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- The projection moment gives the null-fiber bound for a compact product
event. -/
theorem compact_projection_fiber_moment_bound
    {n : ℕ} {α : Fin (n + 1) → Type}
    [∀ i, TopologicalSpace (α i)] [∀ i, T2Space (α i)]
    [∀ i, DecidableEq (α i)]
    [MeasurableSpace (∀ i, α i)] [OpensMeasurableSpace (∀ i, α i)]
    [MeasurableSpace (∀ i : Fin n, α i.succ)]
    [OpensMeasurableSpace (∀ i : Fin n, α i.succ)]
    (μ : Measure (∀ i : Fin n, α i.succ)) [IsProbabilityMeasure μ]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty) (y : α 0)
    (hcons : Measurable (fun x : ∀ i : Fin n, α i.succ => Fin.cons y x))
    (p : ℝ) (hp : 0 < p)
    (hG : Integrable (fun x => Real.exp
        ((talagrandConvexDistance (Fin.tail '' A) x) ^ 2 / 4)) μ ∧
      (∫ x, Real.exp ((talagrandConvexDistance (Fin.tail '' A) x) ^ 2 / 4) ∂μ) ≤ p⁻¹) :
    Integrable (fun x => Real.exp ((talagrandConvexDistance A (Fin.cons y x)) ^ 2 / 4)) μ ∧
      (∫ x, Real.exp ((talagrandConvexDistance A (Fin.cons y x)) ^ 2 / 4) ∂μ) ≤
        2 / p := by
  let g : (∀ i : Fin n, α i.succ) → ℝ :=
    fun x => (talagrandConvexDistance (Fin.tail '' A) x) ^ 2 / 4
  let h : (∀ i : Fin n, α i.succ) → ℝ :=
    fun x => (talagrandConvexDistance A (Fin.cons y x)) ^ 2 / 4
  have hh := (integrable_and_one_le_mapped_compact_moment μ
    (fun x : ∀ i : Fin n, α i.succ => Fin.cons y x) hcons A hA hne).1
  have hpoint : ∀ x, h x ≤ 1 / 4 + g x := by
    intro x
    have hgeom := talagrandConvexDistance_cons_sq_le_projection A hne x y
    dsimp [g, h]
    linarith
  refine ⟨hh, ?_⟩
  exact integral_exp_le_of_zero_fiber μ g h p hp hG.1 hh hG.2 hpoint

end ParetoPeeling.HigherDim
