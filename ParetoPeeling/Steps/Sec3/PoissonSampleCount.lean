import ParetoPeeling.Steps.Sec3.PoissonGeneralInsertion

/-! # Mean counts of finite Poisson samples

For a nonatomic sampling law, the expected number of points in a measurable
set equals the Poisson mean times the sampling probability of that set.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α] [MeasurableEq α]

open Classical in
/-- The expected number of points in a measurable set is its mean intensity. -/
theorem integral_card_poisson_sample_filter (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) {B : Set α} (hB : MeasurableSet B) :
    (∫ p : ℕ × (ℕ → α), (((sampleFinset p.2 p.1).filter (fun x => x ∈ B)).card : ℝ)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    (r : ℝ) * ν.real B := by
  classical
  let F : α → Finset α → ℝ := fun x _ => B.indicator (fun _ => 1) x
  have hsec (n i : ℕ) : Measurable (fun Y : ℕ → α => F (Y i) (sampleFinset Y n)) :=
    (measurable_const.indicator hB).comp (measurable_pi_apply i)
  have hF (n : ℕ) : Measurable (fun p : α × (Finset.range n → α) =>
      F p.1 (insert p.1 (Finset.univ.image p.2))) :=
    (measurable_const.indicator hB).comp measurable_fst
  have hb : ∀ x s, ‖F x s‖ ≤ (1 : ℝ) := by
    intro x s
    by_cases hx : x ∈ B <;> simp [F, hx]
  have h := integral_sum_poisson_points_insertion_of_nonatomic_prefix r ν hna F 1 hsec hF hb
  have hleft (p : ℕ × (ℕ → α)) :
      (∑ x ∈ sampleFinset p.2 p.1, F x (sampleFinset p.2 p.1)) =
        (((sampleFinset p.2 p.1).filter (fun x => x ∈ B)).card : ℝ) := by
    rw [Finset.card_filter]
    simp only [F, Set.indicator_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [hleft] at h
  simpa [F, integral_indicator_const _ hB, measureReal_def] using h

end ParetoPeeling

namespace ParetoPeeling
variable {α : Type*} [MeasurableSpace α] [MeasurableEq α]

open Classical in
/-- The number of sampled points in a measurable set is integrable. -/
theorem integrable_card_poisson_sample_filter (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) {B : Set α} (hB : MeasurableSet B) :
    Integrable (fun p : ℕ × (ℕ → α) =>
      (((sampleFinset p.2 p.1).filter (fun x => x ∈ B)).card : ℝ))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  classical
  letI : DecidableEq α := Classical.decEq α
  let F : α → Finset α → ℝ := fun x _ => B.indicator (fun _ => 1) x
  have hF : Measurable (fun p : α × Finset α => F p.1 p.2) :=
    (measurable_const.indicator hB).comp measurable_fst
  have hb : ∀ x s, ‖F x s‖ ≤ (1 : ℝ) := by
    intro x s
    by_cases hx : x ∈ B <;> simp [F, hx]
  have hsum := integrable_sum_poisson_sample ν r F 1 hF hb
  apply hsum.congr
  filter_upwards [ae_pairwise_distinct_sample r ν hna] with p hp
  have hinj : Set.InjOn p.2 (↑(Finset.range p.1) : Set ℕ) := by
    intro i _ j _ hij
    by_contra hne
    exact hp hne hij
  have himage : (∑ x ∈ sampleFinset p.2 p.1, F x (sampleFinset p.2 p.1)) =
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1) := by
    unfold sampleFinset
    exact Finset.sum_image (f := fun x => F x ((Finset.range p.1).image p.2)) hinj
  rw [← himage, Finset.card_filter]
  simp only [F, Set.indicator_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end ParetoPeeling
