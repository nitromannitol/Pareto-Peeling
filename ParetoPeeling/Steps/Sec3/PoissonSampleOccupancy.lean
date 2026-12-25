import ParetoPeeling.Steps.Sec3.PoissonSampleVoid

/-! # Occupancy probabilities for finite Poisson samples

Avoidance and occupancy of a measurable set are measurable events. Their
probabilities follow from the Poisson void formula.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling
variable {α : Type*} [MeasurableSpace α]

/-- Avoidance of a measurable set by a finite sample is measurable. -/
theorem measurableSet_sampleFinset_avoids {B : Set α} (hB : MeasurableSet B) :
    MeasurableSet {p : ℕ × (ℕ → α) | ∀ x ∈ sampleFinset p.2 p.1, x ∉ B} := by
  classical
  have heq : {p : ℕ × (ℕ → α) | ∀ x ∈ sampleFinset p.2 p.1, x ∉ B} =
      {p | ∀ i ∈ Finset.range p.1, p.2 i ∉ B} := by
    ext p
    simp [sampleFinset]
  rw [heq]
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

/-- The probability that a finite Poisson sample meets a measurable set. -/
theorem poisson_sample_occupancy_probability (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    {B : Set α} (hB : MeasurableSet B) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)).real
      {p : ℕ × (ℕ → α) | ∃ x ∈ sampleFinset p.2 p.1, x ∈ B} =
        1 - Real.exp (-(r : ℝ) * ν.real B) := by
  classical
  have heq : {p : ℕ × (ℕ → α) | ∃ x ∈ sampleFinset p.2 p.1, x ∈ B} =
      {p : ℕ × (ℕ → α) | ∀ x ∈ sampleFinset p.2 p.1, x ∉ B}ᶜ := by
    ext p
    simp
  rw [heq, measureReal_compl (measurableSet_sampleFinset_avoids hB), probReal_univ, poisson_sample_void_probability r ν hB]

end ParetoPeeling
