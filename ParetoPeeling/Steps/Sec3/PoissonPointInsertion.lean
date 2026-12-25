import ParetoPeeling.Steps.Sec3.PoissonSampleInsertion
import ParetoPeeling.Proofs.Sec1.Realization

/-! # Insertion into a finite Poisson point set

For a nonatomic sampling law, the sample indices are almost surely distinct,
so the finite-sample insertion identity is a sum over the Poisson point set.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ParetoPeeling

noncomputable local instance : DecidableEq Plane := Classical.decEq Plane

/-- For nonatomic samples, summing over sampled points equals summing over
sample indices almost surely. -/
theorem integral_sum_sampleFinset_eq_index (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (F : Plane → Finset Plane → ℝ) :
    (∫ p : ℕ × (ℕ → Plane), ∑ x ∈ sampleFinset p.2 p.1,
      F x (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    ∫ p : ℕ × (ℕ → Plane), ∑ i ∈ Finset.range p.1,
      F (p.2 i) (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  classical
  letI : DecidableEq Plane := Classical.decEq Plane
  apply integral_congr_ae
  have hnd := PoissonConstruction.ae_mem_distinct r ν hna
  change ∀ᵐ p ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)),
    Pairwise (fun i j => p.2 i ≠ p.2 j) at hnd
  filter_upwards [hnd] with p hp
  unfold sampleFinset
  have hinj : Set.InjOn p.2 (↑(Finset.range p.1) : Set ℕ) := by
    intro i _ j _ hij
    by_contra hne
    exact hp hne hij
  exact Finset.sum_image (f := fun x => F x ((Finset.range p.1).image p.2)) hinj


/-- The finite sample set represents the Poisson construction almost surely. -/
theorem sampleFinset_eq_poissonConstruction_points_ae (r : ℝ≥0) (ν : Measure Plane) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) :
    ∀ᵐ p ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)),
      (sampleFinset p.2 p.1 : Set Plane) = PoissonConstruction.points p := by
  classical
  have hnd := PoissonConstruction.ae_mem_distinct r ν hna
  change ∀ᵐ p ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)),
    p ∈ PoissonConstruction.distinct at hnd
  filter_upwards [hnd] with p hp
  rw [PoissonConstruction.points, if_pos hp]
  ext x
  simp only [sampleFinset, Finset.coe_image, Finset.coe_range, Set.mem_image,
    Set.mem_Iio]

open Classical in
/-- The insertion identity for a finite Poisson point set with nonatomic
sampling law, under the stated integrability conditions. -/
theorem integral_sum_poisson_points_insertion (r : ℝ≥0) (ν : Measure Plane)
    [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0) (F : Plane → Finset Plane → ℝ)
    (hF : Measurable (fun p : Plane × Finset Plane => F p.1 (insert p.1 p.2)))
    (hint : ∀ n i, i ∈ Finset.range (n + 1) → Integrable
      (fun Y : ℕ → Plane => F (Y i) (sampleFinset Y (n + 1)))
      (Measure.infinitePi fun _ : ℕ => ν))
    (hsum : Integrable (fun p : ℕ × (ℕ → Plane) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (hshift : Integrable (fun p : ℕ × (ℕ → Plane) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1)))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (hprod : ∀ n, Integrable (fun p : Plane × Finset Plane => F p.1 (insert p.1 p.2))
      (ν.prod ((Measure.infinitePi fun _ : ℕ => ν).map (fun Y => sampleFinset Y n)))) :
    (∫ p : ℕ × (ℕ → Plane), ∑ x ∈ sampleFinset p.2 p.1,
      F x (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    (r : ℝ) * ∫ n, ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν
      ∂(Measure.infinitePi fun _ : ℕ => ν) ∂(poissonMeasure r) := by
  rw [integral_sum_sampleFinset_eq_index r ν hna F]
  exact integral_sum_poisson_sample_insertion ν r F hF hint hsum hshift hprod

end ParetoPeeling
