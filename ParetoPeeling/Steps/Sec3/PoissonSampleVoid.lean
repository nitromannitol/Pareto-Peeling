import ParetoPeeling.Steps.Sec3.PoissonGeneratingFunctional

/-! # Void probabilities for finite Poisson samples

The generating functional gives the probability that a Poisson sample has no
points in a measurable set.
-/

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal
namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α]

/-- The probability that none of the sample indices falls in a measurable set. -/
theorem poisson_sample_void_index_probability (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    {B : Set α} (hB : MeasurableSet B) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).real
      {p : ℕ × (ℕ → α) | ∀ i ∈ Finset.range p.1, p.2 i ∉ B} =
        Real.exp (-(r : ℝ) * ν.real B) := by
  classical
  let P := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)
  let E : Set (ℕ × (ℕ → α)) := {p | ∀ i ∈ Finset.range p.1, p.2 i ∉ B}
  let g : α → ℂ := Bᶜ.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hB.compl
  have hb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hE : MeasurableSet E := by
    apply measurableSet_setOf.mpr
    apply measurable_from_prod_countable_right
    intro n
    apply measurableSet_setOf.mp
    have heq : {Y : ℕ → α | ∀ i ∈ Finset.range n, Y i ∉ B} =
        ⋂ i ∈ Finset.range n, (fun Y : ℕ → α => Y i) ⁻¹' Bᶜ := by
      ext Y
      simp
    change MeasurableSet {Y : ℕ → α | ∀ i ∈ Finset.range n, Y i ∉ B}
    rw [heq]
    exact Finset.measurableSet_biInter _ fun i _ => (measurable_pi_apply i) hB.compl
  have hprod (p : ℕ × (ℕ → α)) :
      (∏ i ∈ Finset.range p.1, g (p.2 i)) = E.indicator (fun _ => (1 : ℂ)) p := by
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp]
      apply Finset.prod_eq_one
      intro i hi
      have h := hp i hi
      simp [g, h]
    · rw [Set.indicator_of_notMem hp]
      have : ∃ i ∈ Finset.range p.1, p.2 i ∈ B := by
        simpa [E] using hp
      obtain ⟨i, hi, hmem⟩ := this
      exact Finset.prod_eq_zero hi (by simp [g, hmem])
  have h := integral_prod_poisson_sample r ν hg hb
  have hl : (∫ p : ℕ × (ℕ → α), ∏ i ∈ Finset.range p.1, g (p.2 i) ∂P) =
      (P.real E : ℂ) := by
    simp_rw [hprod]
    rw [integral_indicator_const _ hE]
    simp [measureReal_def, Complex.real_smul]
  have hr : (∫ x, g x ∂ν) = ((1 - ν.real B : ℝ) : ℂ) := by
    rw [show g = Bᶜ.indicator (fun _ => (1 : ℂ)) from rfl, integral_indicator_const _ hB.compl]
    simp [measureReal_compl hB, probReal_univ, Complex.real_smul]
  change (P.real E) = _
  rw [← Complex.ofReal_inj]
  rw [← hl, h, hr, Complex.ofReal_exp]
  congr 1
  push_cast
  ring


/-- The probability that a finite Poisson sample set avoids a measurable set. -/
theorem poisson_sample_void_probability (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    {B : Set α} (hB : MeasurableSet B) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).real
      {p : ℕ × (ℕ → α) | ∀ x ∈ sampleFinset p.2 p.1, x ∉ B} =
        Real.exp (-(r : ℝ) * ν.real B) := by
  classical
  convert poisson_sample_void_index_probability r ν hB using 1
  congr 1
  ext p
  simp [sampleFinset]

end ParetoPeeling
