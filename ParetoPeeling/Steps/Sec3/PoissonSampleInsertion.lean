import ParetoPeeling.Steps.Sec3.PoissonSampleIndependence

/-! # Insertion into finite Poisson samples

Poisson count size bias and exchangeability convert a sum over sample indices
into the contribution of an independent inserted point.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]

/-- For a Poisson number of i.i.d. samples, the expected sum over sample
indices equals the mean count times the expected contribution of a new index. -/
theorem integral_sum_poisson_sample_eq (r : ℝ≥0) (F : α → Finset α → ℝ)
    (hint : ∀ n i, i ∈ Finset.range (n + 1) → Integrable
      (fun Y : ℕ → α => F (Y i) (sampleFinset Y (n + 1)))
      (Measure.infinitePi fun _ : ℕ => ν))
    (hsum : Integrable (fun p : ℕ × (ℕ → α) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (hshift : Integrable (fun p : ℕ × (ℕ → α) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1)))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) :
    (∫ p : ℕ × (ℕ → α), ∑ i ∈ Finset.range p.1,
      F (p.2 i) (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    (r : ℝ) * ∫ p : ℕ × (ℕ → α),
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  classical
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  let g : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | k + 1 => ∫ Y, F (Y k) (sampleFinset Y (k + 1)) ∂Q
  have hsum_eq (n : ℕ) :
      (∫ Y, ∑ i ∈ Finset.range n, F (Y i) (sampleFinset Y n) ∂Q) =
        (n : ℝ) * g n := by
    cases n with
    | zero => simp [g]
    | succ n =>
      simpa only [g, Nat.cast_add, Nat.cast_one] using
        integral_sum_sampleFinset_eq ν n F (fun i hi => hint n i hi)
  have hshift_eq (n : ℕ) :
      (∫ Y, F (Y n) (sampleFinset Y (n + 1)) ∂Q) = g (n + 1) := rfl
  have h1 : Integrable (fun n : ℕ => (n : ℝ) * g n) (poissonMeasure r) := by
    convert hsum.integral_prod_left using 1
    ext n
    exact (hsum_eq n).symm
  have h2 : Integrable (fun n => g (n + 1)) (poissonMeasure r) := by
    exact hshift.integral_prod_left
  rw [integral_prod _ hsum, integral_prod _ hshift]
  change (∫ n, (∫ Y, ∑ i ∈ Finset.range n, F (Y i) (sampleFinset Y n) ∂Q)
      ∂(poissonMeasure r)) = (r : ℝ) *
    ∫ n, (∫ Y, F (Y n) (sampleFinset Y (n + 1)) ∂Q) ∂(poissonMeasure r)
  simp_rw [hsum_eq, hshift_eq]
  exact integral_mul_poissonMeasure_eq r g h1 h2

end ParetoPeeling

namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  (ν : Measure α) [IsProbabilityMeasure ν]

open Classical in
/-- Inserting the next i.i.d. sample can be integrated against its law
independently of the preceding sample set. -/
theorem integral_fresh_sample_eq (n : ℕ) (F : α → Finset α → ℝ)
    (hF : Measurable (fun p : α × Finset α => F p.1 (insert p.1 p.2)))
    (hint : Integrable (fun p : α × Finset α => F p.1 (insert p.1 p.2))
      (ν.prod ((Measure.infinitePi fun _ : ℕ => ν).map (fun Y => sampleFinset Y n)))) :
    (∫ Y, F (Y n) (sampleFinset Y (n + 1))
      ∂(Measure.infinitePi fun _ : ℕ => ν)) =
    ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν
      ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  classical
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  let A : (ℕ → α) → Finset α := fun Y => sampleFinset Y n
  let X : (ℕ → α) → α := fun Y => Y n
  let H : α × Finset α → ℝ := fun p => F p.1 (insert p.1 p.2)
  have hA : Measurable A := measurable_sampleFinset n
  have hX : Measurable X := measurable_pi_apply n
  have hpair : Measurable (fun Y => (X Y, A Y)) := hX.prodMk hA
  have hmap : Q.map (fun Y => (X Y, A Y)) = ν.prod (Q.map A) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hA.aemeasurable).mp
      (indepFun_sampleFinset ν n)]
    rw [Measure.infinitePi_map_eval]
  have hsample (Y : ℕ → α) : sampleFinset Y (n + 1) = insert (Y n) (sampleFinset Y n) := by
    simp only [sampleFinset, Finset.range_add_one, Finset.image_insert]
  haveI : IsProbabilityMeasure (Q.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  calc
    _ = ∫ Y, H (X Y, A Y) ∂Q := by simp only [hsample, H, X, A, Q]
    _ = ∫ p, H p ∂(ν.prod (Q.map A)) := by
      rw [← hmap, integral_map hpair.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ S, ∫ x, H (x, S) ∂ν ∂(Q.map A) := integral_prod_symm _ hint
    _ = ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν ∂Q := by
      rw [integral_map hA.aemeasurable hint.integral_prod_right.aestronglyMeasurable]


open Classical in
/-- A Poisson number of i.i.d. samples satisfies the insertion identity,
with the sum indexed by the sampled points' original indices. -/
theorem integral_sum_poisson_sample_insertion (r : ℝ≥0) (F : α → Finset α → ℝ)
    (hF : Measurable (fun p : α × Finset α => F p.1 (insert p.1 p.2)))
    (hint : ∀ n i, i ∈ Finset.range (n + 1) → Integrable
      (fun Y : ℕ → α => F (Y i) (sampleFinset Y (n + 1)))
      (Measure.infinitePi fun _ : ℕ => ν))
    (hsum : Integrable (fun p : ℕ × (ℕ → α) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (hshift : Integrable (fun p : ℕ × (ℕ → α) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1)))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (hprod : ∀ n, Integrable (fun p : α × Finset α => F p.1 (insert p.1 p.2))
      (ν.prod ((Measure.infinitePi fun _ : ℕ => ν).map (fun Y => sampleFinset Y n)))) :
    (∫ p : ℕ × (ℕ → α), ∑ i ∈ Finset.range p.1,
      F (p.2 i) (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    (r : ℝ) * ∫ n, ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν
      ∂(Measure.infinitePi fun _ : ℕ => ν) ∂(poissonMeasure r) := by
  calc
    _ = (r : ℝ) * ∫ p : ℕ × (ℕ → α),
        F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)) :=
      integral_sum_poisson_sample_eq ν r F hint hsum hshift
    _ = (r : ℝ) * ∫ n, ∫ Y, F (Y n) (sampleFinset Y (n + 1))
        ∂(Measure.infinitePi fun _ : ℕ => ν) ∂(poissonMeasure r) := by
      rw [integral_prod _ hshift]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with n
      exact integral_fresh_sample_eq ν n F hF (hprod n)

end ParetoPeeling
