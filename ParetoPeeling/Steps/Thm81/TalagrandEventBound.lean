import ParetoPeeling.External.Talagrand

/-! Event bounds from the convex-distance concentration input. -/

open MeasureTheory Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- A nonnegative unit-norm weight certifying separation from every point
of a nonempty event gives a lower bound for Talagrand's convex distance. -/
theorem le_talagrandConvexDistance_of_weight
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (hA : A.Nonempty) (x : ∀ i, α i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, (w i)^2 ≤ 1)
    (r : ℝ) (hsep : ∀ y ∈ A, r ≤ ∑ i, if x i ≠ y i then w i else 0) :
    r ≤ talagrandConvexDistance A x := by
  classical
  let D : (ι → ℝ) → (∀ i, α i) → ℝ := fun v y => ∑ i, if x i ≠ y i then v i else 0
  have hnonneg : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∀ y, 0 ≤ D v y := by
    intro v hv y
    exact Finset.sum_nonneg fun i hi => by split <;> simp_all
  have hbounded : BddAbove {z : ℝ | ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧
      (∑ i, (v i)^2) ≤ 1 ∧ z = sInf (D v '' A)} := by
    obtain ⟨y, hy⟩ := hA
    refine ⟨Fintype.card ι, ?_⟩
    rintro z ⟨v, hv, hn, rfl⟩
    have hbelow : BddBelow (D v '' A) := ⟨0, by
      rintro _ ⟨y, hy, rfl⟩
      exact hnonneg v hv y⟩
    have hsum : D v y ≤ Fintype.card ι := by
      calc
        D v y ≤ ∑ i : ι, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have hs : (v i)^2 ≤ ∑ j, (v j)^2 :=
            Finset.single_le_sum (fun j hj => sq_nonneg (v j)) (Finset.mem_univ i)
          have hvone : v i ≤ 1 := by nlinarith [hv i, sq_nonneg (v i - 1)]
          split <;> linarith
        _ = Fintype.card ι := by simp
    exact (csInf_le hbelow ⟨y, hy, rfl⟩).trans hsum
  have hinf : r ≤ sInf (D w '' A) := by
    apply le_csInf (hA.image (D w))
    rintro _ ⟨y, hy, rfl⟩
    exact hsep y hy
  exact hinf.trans (le_csSup hbounded ⟨w, hw, hnorm, rfl⟩)

/-- If every configuration in `B` is at convex distance at least `r` from
`A`, Talagrand's input bounds the product of the two event probabilities. -/
theorem talagrand_product_event_bound
    (hTal : TalagrandProductConcentrationInput)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A B : Set (∀ i, α i)) (hA : MeasurableSet A) (r : ℝ) (hr : 0 ≤ r)
    (hsep : ∀ x ∈ B, r ≤ talagrandConvexDistance A x) :
    (Measure.pi μ A).toReal * (Measure.pi μ B).toReal ≤ Real.exp (-(r ^ 2) / 4) := by
  by_cases hne : A.Nonempty
  · have hsub : B ⊆ {x | r ≤ talagrandConvexDistance A x} := hsep
    have hmeasure : (Measure.pi μ B).toReal ≤
        (Measure.pi μ {x | r ≤ talagrandConvexDistance A x}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    exact (mul_le_mul_of_nonneg_left hmeasure ENNReal.toReal_nonneg).trans
      (hTal ι α μ A hA hne r hr)
  · have hzero : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simpa [hzero] using (Real.exp_pos (-(r ^ 2) / 4)).le


/-- Weighted certificates for configurations in `B` imply a Talagrand
product bound. The certificate may depend on the configuration in `B`. -/
theorem talagrand_product_event_bound_of_certificates
    (hTal : TalagrandProductConcentrationInput)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (α : ι → Type) [∀ i, MeasurableSpace (α i)] [∀ i, DecidableEq (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A B : Set (∀ i, α i)) (hA : MeasurableSet A) (r : ℝ) (hr : 0 ≤ r)
    (hcert : ∀ x ∈ B, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, (w i)^2) ≤ 1 ∧
      ∀ y ∈ A, r ≤ ∑ i, if x i ≠ y i then w i else 0) :
    (Measure.pi μ A).toReal * (Measure.pi μ B).toReal ≤ Real.exp (-(r ^ 2) / 4) := by
  by_cases hne : A.Nonempty
  · apply talagrand_product_event_bound hTal ι α μ A B hA r hr
    intro x hx
    obtain ⟨w, hw, hnorm, hsep⟩ := hcert x hx
    exact le_talagrandConvexDistance_of_weight A hne x w hw hnorm r hsep
  · have hzero : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simpa [hzero] using (Real.exp_pos (-(r ^ 2) / 4)).le

end ParetoPeeling.HigherDim
