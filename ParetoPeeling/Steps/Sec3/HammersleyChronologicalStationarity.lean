import ParetoPeeling.Steps.Sec3.ChronologicalSampleOrder
import ParetoPeeling.Steps.Sec3.HammersleyRandomEventPrefix

/-! # Stationarity with chronological event data

Sorting events by independent times preserves the stationary Poisson law,
even when the number of events and their times are jointly distributed.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal
namespace ParetoPeeling

/-- Chronological sorting preserves the law of a prefix when the initial
state, count and times are jointly independent of the event data. -/
theorem hammersleyEventPrefix_chronological_law
    (ρ : Measure ((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ)) [IsProbabilityMeasure ρ]
    (ν : Measure (Bool × ℝ)) [IsProbabilityMeasure ν] :
    let Q := Measure.infinitePi (fun _ : ℕ => ν)
    (ρ.prod Q).map (fun p => hammersleyEventPrefix p.1.2
      (fun i => p.2 (chronologicalSampleOrder p.1.1.1 p.1.1.2 i)) p.1.1.1) =
    (ρ.prod Q).map (fun p => hammersleyEventPrefix p.1.2 p.2 p.1.1.1) := by
  dsimp only
  let f : ((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) → ℕ → ℕ :=
    fun p i => chronologicalSampleOrder p.1.1 p.1.2 i
  let R : (((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ)) →
      (((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ)) :=
    fun p => (p.1, fun i => p.2 (f p.1 i))
  let F : (((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ)) →
      FinitePointConfiguration ℝ := fun p => hammersleyEventPrefix p.1.2 p.2 p.1.1.1
  have hf (i : ℕ) : Measurable (fun p => f p i) := by
    have h : Measurable (fun p : ℕ × (ℕ → ℝ) => chronologicalSampleOrder p.1 p.2 i) := by
      apply measurable_from_prod_countable_right
      intro n
      exact measurable_chronologicalSampleOrder n i
    exact h.comp measurable_fst
  have hR : Measurable R := by
    apply measurable_fst.prodMk
    apply measurable_pi_lambda
    intro i
    exact measurable_sequence_eval.comp (measurable_snd.prodMk ((hf i).comp measurable_fst))
  have hF : Measurable F :=
    measurable_hammersleyEventPrefix_random.comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hmap : (ρ.prod (Measure.infinitePi fun _ : ℕ => ν)).map R =
      ρ.prod (Measure.infinitePi fun _ : ℕ => ν) :=
    prod_infinitePi_map_reindex ρ ν f hf (fun p => (chronologicalSampleOrder p.1.1 p.1.2).injective)
  change (ρ.prod (Measure.infinitePi fun _ : ℕ => ν)).map (F ∘ R) = _
  rw [← Measure.map_map hF hR, hmap]

/-- Chronologically ordered events preserve an independent uniform Poisson
configuration, for any joint law of the event count and event times. -/
theorem poisson_uniform_hammersleyEventPrefix_chronological_law
    (L rate : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (ρ : Measure (ℕ × (ℕ → ℝ))) [IsProbabilityMeasure ρ] :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    let Q := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
    ((ρ.prod μ).prod Q).map (fun q => hammersleyEventPrefix q.1.2
      (fun i => q.2 (chronologicalSampleOrder q.1.1.1 q.1.1.2 i)) q.1.1.1) = μ := by
  dsimp only
  let ν := realIntervalLaw L
  letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
  let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
  let μ := poissonConfigurationLaw r ν
  letI : IsProbabilityMeasure μ := poissonConfigurationLaw_isProbabilityMeasure r ν
  let p := hammersleyUpdateProbability L rate hL hrate
  let Q := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
  change ((ρ.prod μ).prod Q).map (fun q => hammersleyEventPrefix q.1.2
      (fun i => q.2 (chronologicalSampleOrder q.1.1.1 q.1.1.2 i)) q.1.1.1) = μ
  rw [hammersleyEventPrefix_chronological_law]
  let F : (((ℕ × (ℕ → ℝ)) × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ)) →
      FinitePointConfiguration ℝ := fun q => hammersleyEventPrefix q.1.2 q.2 q.1.1.1
  have hF : Measurable F := measurable_hammersleyEventPrefix_random.comp
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  change ((ρ.prod μ).prod Q).map F = μ
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs),
    lintegral_prod _ (measurable_measure_prodMk_left (hF hs)).aemeasurable]
  calc
    _ = ∫⁻ _ : ℕ × (ℕ → ℝ), μ s ∂ρ := by
      apply lintegral_congr
      intro a
      have hpoint (A : FinitePointConfiguration ℝ) :
          Q (Prod.mk (a, A) ⁻¹' F ⁻¹' s) = (hammersleyEventKernel p ν ^ a.1) A s := by
        change Q ((fun Y => hammersleyEventPrefix A Y a.1) ⁻¹' s) = _
        have hm : Measurable (fun Y => hammersleyEventPrefix A Y a.1) :=
          (measurable_hammersleyEventPrefix a.1).comp (measurable_const.prodMk measurable_id)
        rw [← Measure.map_apply hm hs, hammersleyEventPrefix_law]
      simp_rw [hpoint]
      rw [← Measure.bind_apply hs (Kernel.aemeasurable (hammersleyEventKernel p ν ^ a.1)),
        (poisson_uniform_eventKernel_pow_invariant L rate hL hrate a.1).def]
    _ = _ := by simp

end ParetoPeeling
