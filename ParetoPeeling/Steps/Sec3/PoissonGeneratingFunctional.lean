import ParetoPeeling.Steps.Sec3.PoissonSampleCount

/-! # Generating functional of finite Poisson samples

The product of a bounded measurable test function over a Poisson sample has
an exponential expectation. For a nonatomic law this is the generating
functional of the corresponding finite point set.
-/

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal
namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α]

/-- The integral of a product over i.i.d. samples factors. -/
theorem integral_prod_range_iid (ν : Measure α) [IsProbabilityMeasure ν] {g : α → ℂ}
    (hg : Measurable g) (n : ℕ) :
    (∫ Y, ∏ i ∈ Finset.range n, g (Y i) ∂(Measure.infinitePi fun _ : ℕ => ν)) =
      (∫ x, g x ∂ν) ^ n := by
  have hmeas : Measurable fun y : Finset.range n → α => ∏ i, g (y i) :=
    Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
  calc
    _ = ∫ y, (∏ i : Finset.range n, g (y i))
        ∂((Measure.infinitePi fun _ : ℕ => ν).map (Finset.range n).restrict) := by
      rw [integral_map (Finset.measurable_restrict _).aemeasurable hmeas.aestronglyMeasurable]
      congr with Y
      exact (Finset.prod_coe_sort (Finset.range n) fun i => g (Y i)).symm
    _ = _ := by
      rw [Measure.infinitePi_map_restrict, integral_fintype_prod_eq_prod (fun _ : Finset.range n => g)]
      simp


/-- The generating functional of a Poisson number of i.i.d. samples. -/
theorem integral_prod_poisson_sample (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] {g : α → ℂ}
    (hg : Measurable g) (hbound : ∀ x, ‖g x‖ ≤ 1) :
    (∫ p : ℕ × (ℕ → α), ∏ i ∈ Finset.range p.1, g (p.2 i)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
      Complex.exp ((r : ℂ) * ((∫ x, g x ∂ν) - 1)) := by
  have hm : Measurable (fun p : ℕ × (ℕ → α) => ∏ i ∈ Finset.range p.1, g (p.2 i)) := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun Y : ℕ → α => ∏ i ∈ Finset.range n, g (Y i))
    exact Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
  have hi : Integrable (fun p : ℕ × (ℕ → α) => ∏ i ∈ Finset.range p.1, g (p.2 i))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with p
    rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hbound _)
  rw [integral_prod _ hi]
  simp_rw [integral_prod_range_iid ν hg]
  exact integral_pow_poissonMeasure r _


/-- The generating functional of the finite Poisson point set. -/
theorem integral_prod_poisson_points [MeasurableEq α] (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) {g : α → ℂ} (hg : Measurable g) (hbound : ∀ x, ‖g x‖ ≤ 1) :
    (∫ p : ℕ × (ℕ → α), ∏ x ∈ sampleFinset p.2 p.1, g x
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
      Complex.exp ((r : ℂ) * ((∫ x, g x ∂ν) - 1)) := by
  classical
  letI : DecidableEq α := Classical.decEq α
  calc
    _ = ∫ p : ℕ × (ℕ → α), ∏ i ∈ Finset.range p.1, g (p.2 i)
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
      apply integral_congr_ae
      filter_upwards [ae_pairwise_distinct_sample r ν hna] with p hp
      unfold sampleFinset
      apply Finset.prod_image
      intro i _ j _ hij
      by_contra hne
      exact hp hne hij
    _ = _ := integral_prod_poisson_sample r ν hg hbound

end ParetoPeeling
