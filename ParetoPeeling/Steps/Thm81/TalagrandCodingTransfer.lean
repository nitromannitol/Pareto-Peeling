import ParetoPeeling.Steps.Thm81.TalagrandCompactApproximation
import ParetoPeeling.Steps.Thm81.TalagrandCodingDistance
import ParetoPeeling.Steps.Thm81.TalagrandSectionLifting

/-! # Transfer of convex-distance concentration through coding

Compact-event concentration transfers through measurable coordinate maps
by pruning null sections and approximating the resulting event from within.
-/

open MeasureTheory Set TopologicalSpace

namespace ParetoPeeling.HigherDim

/-- Compact-space convex-distance concentration transfers to a product event
that is the inverse image of a measurable coded event. -/
theorem talagrand_tail_fin_of_coordinate_coding
    {n : ℕ} {α β : Fin n → Type}
    [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, TopologicalSpace (β i)] [∀ i, CompactSpace (β i)]
    [∀ i, T2Space (β i)] [∀ i, SecondCountableTopology (β i)]
    [∀ i, MeasurableSpace (β i)] [∀ i, BorelSpace (β i)]
    [∀ i, DecidableEq (β i)] [PseudoMetrizableSpace (∀ i, β i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i → β i) (hf : ∀ i, Measurable (f i))
    (A : Set (∀ i, α i)) (hne : A.Nonempty)
    (B : Set (∀ i, β i)) (hB : MeasurableSet B)
    (hBA : (fun x i => f i (x i)) ⁻¹' B = A)
    (r : ℝ) (hr : 0 ≤ r) :
    (Measure.pi μ A).toReal *
      (Measure.pi μ {x | r ≤ talagrandConvexDistance A x}).toReal ≤
        Real.exp (-(r ^ 2) / 4) := by
  let ν : ∀ i, Measure (β i) := fun i => (μ i).map (f i)
  letI (i : Fin n) : IsProbabilityMeasure (ν i) := Measure.isProbabilityMeasure_map (hf i).aemeasurable
  let g : (∀ i, α i) → (∀ i, β i) := fun x i => f i (x i)
  have hgm : Measurable g := measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)
  have hmap : (Measure.pi μ).map g = Measure.pi ν := Measure.pi_map_pi (fun i => (hf i).aemeasurable)
  have hνB : Measure.pi ν B = Measure.pi μ A := by
    rw [← hmap, Measure.map_apply hgm hB, hBA]
  let E := positiveSectionCore ν B
  have hE := positiveSectionCore_measurable_measure ν B hB
  let T : Set (∀ i, α i) := {x | r ≤ talagrandConvexDistance A x}
  let b := (Measure.pi μ T).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hb1 : b ≤ 1 := measureReal_le_one
  have hcomp (K : Set (∀ i, β i)) (hKE : K ⊆ E) (hK : IsCompact K) :
      (Measure.pi ν K).toReal * b ≤ Real.exp (-(r ^ 2) / 4) := by
    by_cases hKn : K.Nonempty
    · let U : Set (∀ i, β i) := {y | r ≤ talagrandConvexDistance K y}
      have hsub : T ⊆ g ⁻¹' U := by
        intro x hx
        change r ≤ talagrandConvexDistance K (fun i => f i (x i))
        refine hx.trans (talagrandConvexDistance_le_of_agreement_lifts f A K hne hKn x ?_)
        intro y hy
        obtain ⟨z, hz, ha⟩ := exists_agreement_lift_of_positiveSectionCore μ f hf B hB x y (hKE hy)
        refine ⟨z, ?_, ha⟩
        rw [← hBA]
        exact hz
      have hmeasure : Measure.pi μ T ≤ Measure.pi ν U := by
        calc
          _ ≤ Measure.pi μ (g ⁻¹' U) := measure_mono hsub
          _ ≤ (Measure.pi μ).map g U := Measure.le_map_apply hgm.aemeasurable U
          _ = _ := by rw [hmap]
      have hreal : b ≤ (Measure.pi ν U).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hmeasure
      exact (mul_le_mul_of_nonneg_left hreal ENNReal.toReal_nonneg).trans
        (talagrand_tail_fin_compact β ν K hK hKn r hr)
    · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKn
      simpa [hKempty] using (Real.exp_pos (-(r ^ 2) / 4)).le
  have hresult := measureReal_mul_le_of_compact_subsets (Measure.pi ν) E hE.1 b _ hb0 hb1 hcomp
  rw [hE.2, hνB] at hresult
  exact hresult

end ParetoPeeling.HigherDim
