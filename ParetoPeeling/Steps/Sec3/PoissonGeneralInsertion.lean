import ParetoPeeling.Steps.Sec3.PoissonPrefixInsertion

/-! # Poisson insertion in a general state space

A nonatomic sampling law gives distinct points almost surely. The bounded
insertion identity therefore applies to finite point sets in any state space
with a measurable diagonal.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace ParetoPeeling

variable {α : Type*} [MeasurableSpace α] [MeasurableEq α]

/-- Independent samples from a nonatomic law are almost surely distinct. -/
theorem ae_pairwise_distinct_sample (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν] (hna : ∀ x, ν {x} = 0) :
    ∀ᵐ p ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)),
      Pairwise (fun i j => p.2 i ≠ p.2 j) := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  suffices h : ∀ᵐ p ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)),
      p.2 i ≠ p.2 j from h.mono fun _ h _ => h
  rw [ae_iff]
  have hset : {p : ℕ × (ℕ → α) | ¬p.2 i ≠ p.2 j} =
      univ ×ˢ ((fun Y : ℕ → α => (Y i, Y j)) ⁻¹' diagonal α) := by
    ext p; simp
  rw [hset, Measure.prod_prod, ← Measure.map_apply (by fun_prop) measurableSet_diagonal,
    Measure.infinitePi_map_eval_prod hij, Measure.prod_apply measurableSet_diagonal]
  have : ∀ x : α, Prod.mk x ⁻¹' diagonal α = {x} := fun x => by ext y; simp [eq_comm]
  simp [this, hna]


/-- Under a nonatomic law, the sum over sampled points is the sum over
sample indices. -/
theorem integral_sum_sampleFinset_eq_index_of_nonatomic (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (F : α → Finset α → ℝ) :
    (∫ p : ℕ × (ℕ → α), ∑ x ∈ sampleFinset p.2 p.1,
      F x (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    ∫ p : ℕ × (ℕ → α), ∑ i ∈ Finset.range p.1,
      F (p.2 i) (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)) := by
  classical
  letI : DecidableEq α := Classical.decEq α
  apply integral_congr_ae
  filter_upwards [ae_pairwise_distinct_sample r ν hna] with p hp
  unfold sampleFinset
  have hinj : Set.InjOn p.2 (↑(Finset.range p.1) : Set ℕ) := by
    intro i _ j _ hij
    by_contra hne
    exact hp hne hij
  exact Finset.sum_image (f := fun x => F x ((Finset.range p.1).image p.2)) hinj


open Classical in
/-- The finite Poisson point insertion formula for bounded observables
whose evaluations on finite coordinate tuples are measurable. -/
theorem integral_sum_poisson_points_insertion_of_nonatomic_prefix
    (r : ℝ≥0) (ν : Measure α) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (F : α → Finset α → ℝ) (C : ℝ)
    (hsec : ∀ n i, Measurable (fun Y : ℕ → α => F (Y i) (sampleFinset Y n)))
    (hF : ∀ n, Measurable (fun p : α × (Finset.range n → α) =>
      F p.1 (insert p.1 (Finset.univ.image p.2))))
    (hbound : ∀ x s, ‖F x s‖ ≤ C) :
    (∫ p : ℕ × (ℕ → α), ∑ x ∈ sampleFinset p.2 p.1,
      F x (sampleFinset p.2 p.1)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    (r : ℝ) * ∫ n, ∫ Y, ∫ x, F x (insert x (sampleFinset Y n)) ∂ν
      ∂(Measure.infinitePi fun _ : ℕ => ν) ∂(poissonMeasure r) := by
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  have hint : ∀ n i, i ∈ Finset.range (n + 1) → Integrable
      (fun Y : ℕ → α => F (Y i) (sampleFinset Y (n + 1))) Q := by
    intro n i _
    exact (integrable_const C).mono' (hsec (n + 1) i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Y => hbound _ _)
  have hmeas : Measurable (fun p : ℕ × (ℕ → α) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1)) := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun Y : ℕ → α => ∑ i ∈ Finset.range n, F (Y i) (sampleFinset Y n))
    exact Finset.measurable_sum _ fun i _ => hsec n i
  have hc : Integrable (fun p : ℕ × (ℕ → α) => (p.1 : ℝ) * C)
      ((poissonMeasure r).prod Q) :=
    ((HigherDim.integrable_natCast_poisson r).mul_const C).comp_fst Q
  have hsum : Integrable (fun p : ℕ × (ℕ → α) =>
      ∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1))
      ((poissonMeasure r).prod Q) := by
    apply hc.mono' hmeas.aestronglyMeasurable
    filter_upwards with p
    calc
      ‖∑ i ∈ Finset.range p.1, F (p.2 i) (sampleFinset p.2 p.1)‖ ≤
          ∑ i ∈ Finset.range p.1, ‖F (p.2 i) (sampleFinset p.2 p.1)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range p.1, C := Finset.sum_le_sum fun i _ => hbound _ _
      _ = (p.1 : ℝ) * C := by simp
  have hm : Measurable (fun p : ℕ × (ℕ → α) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))) := by
    apply measurable_from_prod_countable_right
    intro n
    exact hsec (n + 1) n
  have hshift : Integrable (fun p : ℕ × (ℕ → α) =>
      F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))) ((poissonMeasure r).prod Q) :=
    (integrable_const C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound _ _)
  have hprod (n : ℕ) : Integrable (fun p : α × (Finset.range n → α) =>
      F p.1 (insert p.1 (Finset.univ.image p.2)))
      (ν.prod (Q.map (fun Y (i : Finset.range n) => Y i))) := by
    have hA : Measurable (fun Y : ℕ → α => fun i : Finset.range n => Y i) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
    haveI : IsProbabilityMeasure (Q.map (fun Y (i : Finset.range n) => Y i)) :=
      Measure.isProbabilityMeasure_map hA.aemeasurable
    exact (integrable_const C).mono' (hF n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound _ _)
  rw [integral_sum_sampleFinset_eq_index_of_nonatomic r ν hna F]
  calc
    _ = (r : ℝ) * ∫ p : ℕ × (ℕ → α),
        F (p.2 p.1) (sampleFinset p.2 (p.1 + 1))
        ∂((poissonMeasure r).prod Q) :=
      integral_sum_poisson_sample_eq ν r F hint hsum hshift
    _ = (r : ℝ) * ∫ n, ∫ Y, F (Y n) (sampleFinset Y (n + 1)) ∂Q ∂(poissonMeasure r) := by
      rw [integral_prod _ hshift]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with n
      exact integral_fresh_sample_of_prefix ν n F (hF n) (hprod n)

end ParetoPeeling
