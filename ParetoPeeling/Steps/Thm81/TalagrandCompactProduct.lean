import ParetoPeeling.Steps.Thm81.TalagrandCompactProductStep
import ParetoPeeling.Steps.Thm81.TalagrandEmptyProduct
import Mathlib.MeasureTheory.Integral.Pi

/-! # Compact product exponential moment

The exponential-moment inequality for convex distance follows by induction
on the number of coordinates for compact events in compact metric products.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- Talagrand's exponential-moment inequality for a compact event in a
finite product of compact second-countable Hausdorff spaces. -/
theorem talagrand_exp_moment_fin_compact
    {n : ℕ} (α : Fin n → Type)
    [∀ i, TopologicalSpace (α i)] [∀ i, CompactSpace (α i)]
    [∀ i, T2Space (α i)] [∀ i, SecondCountableTopology (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, BorelSpace (α i)]
    [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (∀ i, α i)) (hA : IsCompact A) (hne : A.Nonempty) :
    Integrable (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)) (Measure.pi μ) ∧
      (Measure.pi μ A).toReal *
        (∫ x, Real.exp ((talagrandConvexDistance A x) ^ 2 / 4) ∂(Measure.pi μ)) ≤ 1 := by
  induction n with
  | zero => exact talagrand_exp_moment_of_isEmpty _ α μ A hne
  | succ n ih =>
    let ν := Measure.pi (fun i : Fin n => μ i.succ)
    have hind : ∀ K : Set (∀ i : Fin n, α i.succ), IsCompact K → K.Nonempty →
        Integrable (fun x => Real.exp ((talagrandConvexDistance K x) ^ 2 / 4)) ν ∧
          (ν K).toReal * (∫ x, Real.exp ((talagrandConvexDistance K x) ^ 2 / 4) ∂ν) ≤ 1 := by
      intro K hK hKne
      exact ih (fun i => α i.succ) (fun i => μ i.succ) K hK hKne
    have h := compact_product_moment_step ν (μ 0) A hA hne hind
    let e : ((∀ i : Fin n, α i.succ) × α 0) ≃ᵐ (∀ i, α i) :=
      MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove α 0).symm
    have he : MeasurePreserving e (ν.prod (μ 0)) (Measure.pi μ) := by
      exact (measurePreserving_piFinSuccAbove μ 0).symm.comp Measure.measurePreserving_swap
    have he_apply (z : (∀ i : Fin n, α i.succ) × α 0) : e z = Fin.cons z.2 z.1 := by
      change (MeasurableEquiv.piFinSuccAbove α 0).symm (z.2, z.1) = _
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero, Equiv.coe_fn_mk]
      congr 1
    have hefun : (e : ((∀ i : Fin n, α i.succ) × α 0) → (∀ i, α i)) =
        fun z => Fin.cons z.2 z.1 := funext he_apply
    have h_int : Integrable (fun z => Real.exp ((talagrandConvexDistance A (Fin.cons z.2 z.1)) ^ 2 / 4)) (ν.prod (μ 0)) ↔
        Integrable (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)) (Measure.pi μ) := by
      simpa only [hefun, Function.comp_def] using (he.integrable_comp_emb e.measurableEmbedding
        (g := fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4)))
    have h_measure : ν.prod (μ 0) (e ⁻¹' A) = Measure.pi μ A := he.measure_preimage hA.isClosed.measurableSet.nullMeasurableSet
    have h_integral := he.integral_comp' (fun x => Real.exp ((talagrandConvexDistance A x) ^ 2 / 4))
    rw [hefun] at h_integral h_measure
    exact ⟨h_int.mp h.1, by rw [← h_measure, ← h_integral]; exact h.2⟩

end ParetoPeeling.HigherDim
