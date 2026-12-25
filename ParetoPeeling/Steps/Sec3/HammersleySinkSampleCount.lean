import ParetoPeeling.Steps.Sec3.HammersleySampleFreshness

/-! # Number of sampled sink events

The number of sink flags in a Poisson-sized iid event sample has finite mean
equal to the event mean times the sink probability.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The number of sink flags among the first `n` event data. -/
def hammersleySampleSinkCount (n : ℕ) (events : ℕ → Bool × ℝ) : ℕ :=
  ∑ i ∈ Finset.range n, if (events i).1 then 0 else 1

/-- A Poisson-sized iid event sequence has an integrable sink count. -/
theorem integrable_hammersleySampleSinkCount (r : ℝ≥0) (p : unitInterval)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun q : ℕ × (ℕ → Bool × ℝ) => (hammersleySampleSinkCount q.1 q.2 : ℝ))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν)) := by
  let M := (bernoulliMeasure true false p).prod ν
  let F : (Bool × ℝ) → Finset (Bool × ℝ) → ℝ := fun e _ => if e.1 then 0 else 1
  have hF : Measurable (fun q : (Bool × ℝ) × Finset (Bool × ℝ) => F q.1 q.2) := by
    apply Measurable.ite
    · exact measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const
    · exact measurable_const
    · exact measurable_const
  have hb : ∀ e s, ‖F e s‖ ≤ (1 : ℝ) := by
    intro ⟨b, x⟩ s
    cases b <;> simp [F]
  have h := integrable_sum_poisson_sample M r F 1 hF hb
  convert h using 1
  funext q
  simp only [hammersleySampleSinkCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, F]

/-- The expected number of sinks is the Poisson event mean times the
probability of a sink. -/
theorem integral_hammersleySampleSinkCount (r : ℝ≥0) (p : unitInterval)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∫ q : ℕ × (ℕ → Bool × ℝ), (hammersleySampleSinkCount q.1 q.2 : ℝ)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν))) =
      (r : ℝ) * (1 - (p : ℝ)) := by
  let M := (bernoulliMeasure true false p).prod ν
  let Q := Measure.infinitePi (fun _ : ℕ => M)
  let F : (Bool × ℝ) → Finset (Bool × ℝ) → ℝ := fun e _ => if e.1 then 0 else 1
  have hm : Measurable (fun e : Bool × ℝ => if e.1 then (0 : ℝ) else 1) := by
    apply Measurable.ite
    · exact measurableSet_eq_fun measurable_fst measurable_const
    · exact measurable_const
    · exact measurable_const
  have hb (e : Bool × ℝ) : ‖F e ∅‖ ≤ 1 := by
    rcases e with ⟨b, x⟩
    cases b <;> simp [F]
  have hsec (n i : ℕ) : Integrable (fun Y : ℕ → Bool × ℝ => F (Y i) (sampleFinset Y n)) Q := by
    apply (integrable_const (1 : ℝ)).mono'
      ((hm.comp (measurable_pi_apply i)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun Y => hb (Y i)
  have hshiftm : Measurable (fun q : ℕ × (ℕ → Bool × ℝ) => F (q.2 q.1) (sampleFinset q.2 (q.1 + 1))) := by
    apply measurable_from_prod_countable_right
    intro n
    exact hm.comp (measurable_pi_apply n)
  have hshift : Integrable (fun q : ℕ × (ℕ → Bool × ℝ) => F (q.2 q.1) (sampleFinset q.2 (q.1 + 1)))
      ((poissonMeasure r).prod Q) :=
    (integrable_const (1 : ℝ)).mono' hshiftm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => hb (q.2 q.1))
  have hsum : Integrable (fun q : ℕ × (ℕ → Bool × ℝ) =>
      ∑ i ∈ Finset.range q.1, F (q.2 i) (sampleFinset q.2 q.1)) ((poissonMeasure r).prod Q) := by
    convert integrable_hammersleySampleSinkCount r p ν using 1
    funext q
    simp only [hammersleySampleSinkCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, F]
  have h := integral_sum_poisson_sample_eq M r F (fun n i _ => hsec (n + 1) i) hsum hshift
  have heval (n : ℕ) : (∫ Y, F (Y n) (sampleFinset Y (n + 1)) ∂Q) = 1 - (p : ℝ) := by
    have hM : Integrable (fun e : Bool × ℝ => if e.1 then (0 : ℝ) else 1) M :=
      (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun e => by cases e.1 <;> simp)
    change (∫ Y, (if (Y n).1 then (0 : ℝ) else 1) ∂Q) = _
    rw [← integral_map (μ := Q) (φ := fun Y : ℕ → Bool × ℝ => Y n)
      (f := fun e : Bool × ℝ => if e.1 then (0 : ℝ) else 1)
      (measurable_pi_apply n).aemeasurable hm.aestronglyMeasurable,
      Measure.infinitePi_map_eval, integral_prod _ hM, integral_bernoulliMeasure]
    simp [smul_eq_mul]
  have hshiftmean : (∫ q : ℕ × (ℕ → Bool × ℝ), F (q.2 q.1) (sampleFinset q.2 (q.1 + 1))
      ∂((poissonMeasure r).prod Q)) = 1 - (p : ℝ) := by
    rw [integral_prod _ hshift]
    simp_rw [heval]
    simp
  rw [hshiftmean] at h
  simpa only [hammersleySampleSinkCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, F] using h

end ParetoPeeling
