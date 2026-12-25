import ParetoPeeling.Steps.Sec3.FinitePointSum

/-! # Poisson insertion on finite configurations

For a finite Poisson configuration, summing a bounded measurable observable
over its points has the same expectation as inserting an independent point
and multiplying by the mean count.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

open Classical in
/-- The image of finitely many measurable points is a measurable configuration. -/
theorem FinitePointConfiguration.measurable_image {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι) (Y : Ω → ι → ℝ)
    (hY : ∀ i ∈ s, Measurable (fun ω => Y ω i)) :
    Measurable (fun ω => (⟨s.image (Y ω)⟩ : FinitePointConfiguration ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.image_empty] using
      (measurable_const : Measurable (fun _ : Ω => (⟨∅⟩ : FinitePointConfiguration ℝ)))
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Measurable (fun ω => Y ω i) := by
      intro i hi
      exact hY i (Finset.mem_insert_of_mem hi)
    have hω : Measurable (fun ω =>
        FinitePointConfiguration.insertPoint ((⟨s.image (Y ω)⟩ : FinitePointConfiguration ℝ), Y ω a)) :=
      FinitePointConfiguration.measurable_insertPoint.comp
        ((ih hs).prodMk (hY a (Finset.mem_insert_self _ _)))
    convert hω using 1
    ext ω
    simp [FinitePointConfiguration.insertPoint, Finset.image_insert]

open Classical in
/-- The set of the first `n` sample points is a measurable configuration. -/
theorem FinitePointConfiguration.measurable_sampleFinset (n : ℕ) : Measurable (fun Y : ℕ → ℝ =>
    (⟨sampleFinset Y n⟩ : FinitePointConfiguration ℝ)) := by
  have h := FinitePointConfiguration.measurable_image (Finset.range n) (fun Y : ℕ → ℝ => Y)
    (fun i _ => measurable_pi_apply i)
  simpa [sampleFinset] using h


open Classical in
/-- The Poisson insertion identity for sample coordinates. -/
theorem poisson_sample_mecke (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (Φ : ℝ × FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hΦ : Measurable Φ) (hbound : ∀ p, ‖Φ p‖ ≤ C) :
    (∫ p : ℕ × (ℕ → ℝ), ∑ x ∈ sampleFinset p.2 p.1,
      Φ (x, ⟨sampleFinset p.2 p.1⟩)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν))) =
    (r : ℝ) * ∫ n, ∫ Y, ∫ x, Φ (x, ⟨insert x (sampleFinset Y n)⟩) ∂ν
      ∂(Measure.infinitePi fun _ : ℕ => ν) ∂(poissonMeasure r) := by
  classical
  letI : DecidableEq ℝ := Classical.decEq ℝ
  let F : ℝ → Finset ℝ → ℝ := fun x A => Φ (x, ⟨A⟩)
  have hsec (n i : ℕ) : Measurable (fun Y : ℕ → ℝ => F (Y i) (sampleFinset Y n)) :=
    hΦ.comp ((measurable_pi_apply i).prodMk (FinitePointConfiguration.measurable_sampleFinset n))
  have hF (n : ℕ) : Measurable (fun p : ℝ × (Finset.range n → ℝ) =>
      F p.1 (insert p.1 (Finset.univ.image p.2))) := by
    have hA : Measurable (fun p : ℝ × (Finset.range n → ℝ) =>
        (⟨Finset.univ.image p.2⟩ : FinitePointConfiguration ℝ)) :=
      FinitePointConfiguration.measurable_image Finset.univ (fun (p : ℝ × (Finset.range n → ℝ)) i => p.2 i)
        (fun i _ => (measurable_pi_apply i).comp measurable_snd)
    have hin : Measurable (fun p : ℝ × (Finset.range n → ℝ) =>
        FinitePointConfiguration.insertPoint (⟨Finset.univ.image p.2⟩, p.1)) :=
      FinitePointConfiguration.measurable_insertPoint.comp (hA.prodMk measurable_fst)
    exact hΦ.comp (measurable_fst.prodMk hin)
  have hb : ∀ x A, ‖F x A‖ ≤ C := fun x A => hbound (x, ⟨A⟩)
  exact integral_sum_poisson_points_insertion_of_nonatomic_prefix r ν hna F C hsec hF hb


open Classical in
/-- The Poisson insertion identity for bounded measurable observables. -/
theorem poissonConfigurationLaw_mecke (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (Φ : ℝ × FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hΦ : Measurable Φ) (hbound : ∀ p, ‖Φ p‖ ≤ C) :
    (∫ A : FinitePointConfiguration ℝ, ∑ x ∈ A.points, Φ (x, A)
      ∂(poissonConfigurationLaw r ν)) =
    (r : ℝ) * ∫ A, ∫ x, Φ (x, FinitePointConfiguration.insertPoint (A, x)) ∂ν
      ∂(poissonConfigurationLaw r ν) := by
  classical
  letI : DecidableEq ℝ := Classical.decEq ℝ
  let P := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)
  let μ := poissonConfigurationLaw r ν
  let H : FinitePointConfiguration ℝ → ℝ := fun A =>
    ∫ x, Φ (x, FinitePointConfiguration.insertPoint (A, x)) ∂ν
  haveI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  have hG : Measurable (fun p : FinitePointConfiguration ℝ × ℝ =>
      Φ (p.2, FinitePointConfiguration.insertPoint p)) :=
    hΦ.comp (measurable_snd.prodMk FinitePointConfiguration.measurable_insertPoint)
  have hGint : Integrable (fun p : FinitePointConfiguration ℝ × ℝ =>
      Φ (p.2, FinitePointConfiguration.insertPoint p)) (μ.prod ν) :=
    (integrable_const C).mono' hG.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound _)
  have hH : Integrable H μ := hGint.integral_prod_left
  have hHae : ∀ᵐ p ∂P, H (FinitePointConfiguration.sample p) =
      ∫ x, Φ (x, ⟨insert x (sampleFinset p.2 p.1)⟩) ∂ν := by
    filter_upwards [FinitePointConfiguration.sample_points_ae r ν hna] with p hp
    unfold H
    congr with x
    cases hcfg : FinitePointConfiguration.sample p with
    | mk A =>
      simp only [hcfg] at hp
      simp [FinitePointConfiguration.insertPoint, hp]
  have hHcomp : Integrable (fun p : ℕ × (ℕ → ℝ) =>
      ∫ x, Φ (x, ⟨insert x (sampleFinset p.2 p.1)⟩) ∂ν) P := by
    apply (hH.comp_aemeasurable FinitePointConfiguration.measurable_sample.aemeasurable).congr
    exact hHae
  have hl : (∫ A : FinitePointConfiguration ℝ, ∑ x ∈ A.points, Φ (x, A) ∂μ) =
      ∫ p : ℕ × (ℕ → ℝ), ∑ x ∈ sampleFinset p.2 p.1,
        Φ (x, ⟨sampleFinset p.2 p.1⟩) ∂P := by
    rw [show μ = P.map FinitePointConfiguration.sample from rfl,
      integral_map FinitePointConfiguration.measurable_sample.aemeasurable
        (FinitePointConfiguration.measurable_sum Φ hΦ).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [FinitePointConfiguration.sample_points_ae r ν hna] with p hp
    cases hcfg : FinitePointConfiguration.sample p with
    | mk A =>
      simp only [hcfg] at hp ⊢
      rw [hp]
  have hr : (∫ A, H A ∂μ) =
      ∫ n, ∫ Y, ∫ x, Φ (x, ⟨insert x (sampleFinset Y n)⟩) ∂ν
        ∂(Measure.infinitePi fun _ : ℕ => ν) ∂(poissonMeasure r) := by
    rw [show μ = P.map FinitePointConfiguration.sample from rfl,
      integral_map FinitePointConfiguration.measurable_sample.aemeasurable hH.aestronglyMeasurable,
      ← integral_prod _ hHcomp]
    exact integral_congr_ae hHae
  change _ = (r : ℝ) * ∫ A, H A ∂μ
  rw [hl, hr]
  exact poisson_sample_mecke r ν hna Φ C hΦ hbound


open Classical in
/-- The sum side of the Poisson insertion identity is integrable. -/
theorem poissonConfigurationLaw_integrable_point_sum (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) (Φ : ℝ × FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hΦ : Measurable Φ) (hbound : ∀ p, ‖Φ p‖ ≤ C) :
    Integrable (fun A : FinitePointConfiguration ℝ => ∑ x ∈ A.points, Φ (x, A))
      (poissonConfigurationLaw r ν) := by
  classical
  letI : DecidableEq ℝ := Classical.decEq ℝ
  have hc : Integrable (fun A : FinitePointConfiguration ℝ => (A.points.card : ℝ) * C)
      (poissonConfigurationLaw r ν) := by
    simpa [FinitePointConfiguration.count] using
      (poissonConfigurationLaw_integrable_count r ν hna MeasurableSet.univ).mul_const C
  apply hc.mono' (FinitePointConfiguration.measurable_sum Φ hΦ).aestronglyMeasurable
  filter_upwards with A
  calc
    ‖∑ x ∈ A.points, Φ (x, A)‖ ≤ ∑ x ∈ A.points, ‖Φ (x, A)‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ A.points, C := Finset.sum_le_sum fun x _ => hbound (x, A)
    _ = (A.points.card : ℝ) * C := by simp

/-- The insertion side of the Poisson identity is integrable. -/
theorem poissonConfigurationLaw_integrable_insertion (r : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Φ : ℝ × FinitePointConfiguration ℝ → ℝ) (C : ℝ)
    (hΦ : Measurable Φ) (hbound : ∀ p, ‖Φ p‖ ≤ C) :
    Integrable (fun A : FinitePointConfiguration ℝ =>
      ∫ x, Φ (x, FinitePointConfiguration.insertPoint (A, x)) ∂ν)
      (poissonConfigurationLaw r ν) := by
  let μ := poissonConfigurationLaw r ν
  haveI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  have hG : Measurable (fun p : FinitePointConfiguration ℝ × ℝ =>
      Φ (p.2, FinitePointConfiguration.insertPoint p)) :=
    hΦ.comp (measurable_snd.prodMk FinitePointConfiguration.measurable_insertPoint)
  have hi : Integrable (fun p : FinitePointConfiguration ℝ × ℝ =>
      Φ (p.2, FinitePointConfiguration.insertPoint p)) (μ.prod ν) :=
    (integrable_const C).mono' hG.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound _)
  exact hi.integral_prod_left

end ParetoPeeling
