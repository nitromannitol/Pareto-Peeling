import ParetoPeeling.Steps.Sec3.PoissonPointInsertion
import ParetoPeeling.Steps.Thm81.Integrability

open MeasureTheory ProbabilityTheory
open scoped NNReal
/-! # Bounded Poisson insertion observables

Bounded observables measurable for the finite-set measurable structure satisfy
the integrability hypotheses in the finite Poisson point-set insertion identity.
-/

namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable (ν : Measure α) [IsProbabilityMeasure ν]

open Classical in
/-- Inserting a point into a finite set is measurable. -/
theorem measurable_insert_sample : Measurable (fun p : α × Finset α => insert p.1 p.2) := by
  classical
  apply measurable_finset_iff.mpr
  intro a
  apply measurableSet_setOf.mp
  have h : {p : α × Finset α | a ∈ insert p.1 p.2} =
      {p | p.1 = a} ∪ {p | a ∈ p.2} := by
    ext p
    simp [eq_comm]
  rw [h]
  apply MeasurableSet.union
  · change MeasurableSet (Prod.fst ⁻¹' ({a} : Set α))
    exact measurable_fst (measurableSet_singleton a)
  · exact (measurable_finset_mem a).comp measurable_snd |>.setOf

/-- A bounded observable summed over a Poisson number of samples is integrable. -/
theorem integrable_sum_poisson_sample (r : ℝ≥0) (F : α → Finset α → ℝ) (C : ℝ)
    (hF : Measurable (fun p : α × Finset α => F p.1 p.2))
    (hbound : ∀ x s, ‖F x s‖ ≤ C) :
    Integrable (fun p : ℕ × (ℕ → α) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  have hsec (n i : ℕ) : Measurable (fun Y : ℕ → α => F (Y i) (sampleFinset Y n)) :=
    hF.comp ((measurable_pi_apply i).prodMk (measurable_sampleFinset n))
  have hm : Measurable (fun p : ℕ × (ℕ → α) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1)) := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun Y : ℕ → α => ∑ i ∈ Finset.range n, F (Y i) (sampleFinset Y n))
    exact Finset.measurable_sum _ fun i _ => hsec n i
  have hc : Integrable (fun p : ℕ × (ℕ → α) => (p.1 : ℝ) * C)
      ((poissonMeasure r).prod Q) :=
    ((HigherDim.integrable_natCast_poisson r).mul_const C).comp_fst Q
  apply hc.mono' hm.aestronglyMeasurable
  filter_upwards with p
  calc
    ‖∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1)‖ ≤
        ∑ i ∈ Finset.range p.1, ‖F (p.2 i) (sampleFinset p.2 p.1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range p.1, C := Finset.sum_le_sum fun i _ => hbound _ _
    _ = (p.1 : ℝ) * C := by simp

end ParetoPeeling

namespace ParetoPeeling

noncomputable local instance : DecidableEq Plane := Classical.decEq Plane

/-- Finite planar Poisson point sets satisfy the insertion identity for every
bounded observable measurable for the finite-set measurable structure. -/
theorem integral_sum_poisson_points_insertion_of_bounded
    (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (F : Plane → Finset Plane → ℝ) (C : ℝ)
    (hF : Measurable (fun p : Plane × Finset Plane => F p.1 p.2))
    (hbound : ∀ x s, ‖F x s‖ ≤ C) :
    (∫ p : ℕ × (ℕ → Plane), ∑ x ∈ sampleFinset p.2 p.1,
      F x (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    (r : ℝ) * ∫ n, ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν
      ∂(Measure.infinitePi fun _ : ℕ => ν) ∂(poissonMeasure r) := by
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  have hsec (n i : ℕ) : Measurable (fun Y : ℕ → Plane => F (Y i) (sampleFinset Y n)) :=
    hF.comp ((measurable_pi_apply i).prodMk (measurable_sampleFinset n))
  have hins : Measurable (fun p : Plane × Finset Plane => F p.1 (insert p.1 p.2)) :=
    hF.comp (measurable_fst.prodMk measurable_insert_sample)
  have hint : ∀ n i, i ∈ Finset.range (n + 1) → Integrable
      (fun Y : ℕ → Plane => F (Y i) (sampleFinset Y (n + 1))) Q := by
    intro n i _
    exact (integrable_const C).mono' (hsec (n + 1) i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Y => hbound _ _)
  have hsum : Integrable (fun p : ℕ × (ℕ → Plane) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1))
      ((poissonMeasure r).prod Q) := integrable_sum_poisson_sample ν r F C hF hbound
  have hm : Measurable (fun p : ℕ × (ℕ → Plane) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))) := by
    apply measurable_from_prod_countable_right
    intro n
    exact hsec (n + 1) n
  have hshift : Integrable (fun p : ℕ × (ℕ → Plane) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))) ((poissonMeasure r).prod Q) :=
    (integrable_const C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound _ _)
  have hprod (n : ℕ) : Integrable (fun p : Plane × Finset Plane =>
      F p.1 (insert p.1 p.2)) (ν.prod (Q.map (fun Y => sampleFinset Y n))) := by
    haveI : IsProbabilityMeasure (Q.map (fun Y => sampleFinset Y n)) :=
      Measure.isProbabilityMeasure_map (measurable_sampleFinset n).aemeasurable
    exact (integrable_const C).mono' hins.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound _ _)
  exact integral_sum_poisson_points_insertion r ν hna F hins hint hsum hshift hprod

end ParetoPeeling
