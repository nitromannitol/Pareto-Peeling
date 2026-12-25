import ParetoPeeling.Steps.Sec3.HammersleyEventPrefix
import ParetoPeeling.Steps.Sec3.PoissonPrefixInsertion

/-! # Laws of Hammersley event prefixes

Independent event data generate the iterates of the Hammersley event kernel.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal
namespace ParetoPeeling

/-- The first `n` events determine the configuration after `n` steps. -/
theorem hammersleyEventPrefix_congr (A : FinitePointConfiguration ℝ)
    (events events' : ℕ → Bool × ℝ) (n : ℕ)
    (h : ∀ i < n, events i = events' i) :
    hammersleyEventPrefix A events n = hammersleyEventPrefix A events' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hammersleyEventPrefix]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- The next event is independent of the state built from preceding events. -/
theorem indepFun_hammersleyEventPrefix (ρ : Measure (Bool × ℝ)) [IsProbabilityMeasure ρ]
    (A : FinitePointConfiguration ℝ) (n : ℕ) :
    IndepFun (fun Y : ℕ → Bool × ℝ => Y n) (fun Y => hammersleyEventPrefix A Y n)
      (Measure.infinitePi fun _ : ℕ => ρ) := by
  classical
  let extend : (Finset.range n → Bool × ℝ) → (ℕ → Bool × ℝ) :=
    fun x i => if hi : i ∈ Finset.range n then x ⟨i, hi⟩ else (false, 0)
  have hext : Measurable extend := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ Finset.range n
    · simpa only [extend, dif_pos hi] using (measurable_pi_apply (⟨i, hi⟩ : Finset.range n))
    · simpa only [extend, dif_neg hi] using (measurable_const : Measurable (fun _ : Finset.range n → Bool × ℝ => (false, (0 : ℝ))))
  have hp : Measurable (fun x => hammersleyEventPrefix A (extend x) n) :=
    (measurable_hammersleyEventPrefix n).comp (measurable_const.prodMk hext)
  have h := (indepFun_samplePrefix ρ n).comp measurable_id hp
  have heq (Y : ℕ → Bool × ℝ) : hammersleyEventPrefix A (extend (fun i => Y i)) n =
      hammersleyEventPrefix A Y n := by
    apply hammersleyEventPrefix_congr
    intro i hi
    simp only [extend, dif_pos (Finset.mem_range.mpr hi)]
  simpa only [Function.comp_def, id_eq, heq] using h

/-- The law of a finite iid event prefix is the corresponding kernel power. -/
theorem hammersleyEventPrefix_law (p : unitInterval) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (A : FinitePointConfiguration ℝ) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν).map
      (fun Y => hammersleyEventPrefix A Y n) = (hammersleyEventKernel p ν ^ n) A := by
  let ρ := (bernoulliMeasure true false p).prod ν
  let Q := Measure.infinitePi (fun _ : ℕ => ρ)
  let κ := hammersleyEventKernel p ν
  haveI : IsProbabilityMeasure ρ := inferInstance
  change Q.map (fun Y => hammersleyEventPrefix A Y n) = (κ ^ n) A
  induction n with
  | zero =>
    change Q.map (fun _ => A) = Kernel.id A
    rw [Measure.map_const, measure_univ, one_smul, Kernel.id_apply]
  | succ n ih =>
    let X : (ℕ → Bool × ℝ) → FinitePointConfiguration ℝ := fun Y => hammersleyEventPrefix A Y n
    let E : (ℕ → Bool × ℝ) → Bool × ℝ := fun Y => Y n
    have hX : Measurable X := (measurable_hammersleyEventPrefix n).comp
      (measurable_const.prodMk measurable_id)
    have hE : Measurable E := measurable_pi_apply n
    have hpair : Q.map (fun Y => (X Y, E Y)) = (Q.map X).prod ρ := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hE.aemeasurable).mp
        (indepFun_hammersleyEventPrefix ρ A n).symm]
      rw [Measure.infinitePi_map_eval]
    have hstep : Q.map (fun Y => hammersleyEventPrefix A Y (n + 1)) =
        ((Q.map X).prod ρ).map hammersleyEventStep := by
      rw [← hpair, Measure.map_map measurable_hammersleyEventStep (hX.prodMk hE)]
      rfl
    rw [hstep, ih, pow_succ']
    change _ = (κ ∘ₖ (κ ^ n)) A
    rw [Kernel.comp_apply]
    ext s hs
    rw [Measure.map_apply measurable_hammersleyEventStep hs,
      Measure.prod_apply (measurable_hammersleyEventStep hs),
      Measure.bind_apply hs (Kernel.aemeasurable κ)]
    apply lintegral_congr
    intro B
    rw [hammersleyEventKernel_apply]
    change _ = (ρ.map (fun e => hammersleyEventStep (B, e))) s
    have hm : Measurable (fun e => hammersleyEventStep (B, e)) :=
      measurable_hammersleyEventStep.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm hs]
    rfl

/-- An independent initial configuration evolves according to the iterated kernel. -/
theorem hammersleyEventPrefix_law_of_initial (p : unitInterval) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (μ : Measure (FinitePointConfiguration ℝ)) [IsProbabilityMeasure μ]
    (n : ℕ) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν)).map
      (fun q => hammersleyEventPrefix q.1 q.2 n) = μ.bind (hammersleyEventKernel p ν ^ n) := by
  let Q := Measure.infinitePi (fun _ : ℕ => (bernoulliMeasure true false p).prod ν)
  let κ := hammersleyEventKernel p ν
  change (μ.prod Q).map (fun q => hammersleyEventPrefix q.1 q.2 n) = μ.bind (κ ^ n)
  ext s hs
  rw [Measure.map_apply (measurable_hammersleyEventPrefix n) hs,
    Measure.prod_apply (measurable_hammersleyEventPrefix n hs),
    Measure.bind_apply hs (Kernel.aemeasurable (κ ^ n))]
  apply lintegral_congr
  intro A
  have hm : Measurable (fun Y => hammersleyEventPrefix A Y n) :=
    (measurable_hammersleyEventPrefix n).comp (measurable_const.prodMk measurable_id)
  change Q ((fun Y => hammersleyEventPrefix A Y n) ⁻¹' s) = ((κ ^ n) A) s
  rw [← Measure.map_apply hm hs, hammersleyEventPrefix_law]

/-- Independent iid event prefixes preserve a uniform Poisson configuration. -/
theorem poisson_uniform_hammersleyEventPrefix_law (L rate : ℝ) (hL : 0 < L)
    (hrate : 0 < rate) (n : ℕ) :
    let ν := realIntervalLaw L
    letI : IsProbabilityMeasure ν := realIntervalLaw_isProbabilityMeasure hL
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate.le hL.le⟩
    let μ := poissonConfigurationLaw r ν
    let p := hammersleyUpdateProbability L rate hL hrate
    (μ.prod (Measure.infinitePi fun _ : ℕ => (bernoulliMeasure true false p).prod ν)).map
      (fun q => hammersleyEventPrefix q.1 q.2 n) = μ := by
  dsimp only
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  letI : IsProbabilityMeasure (poissonConfigurationLaw
      ⟨rate * L, mul_nonneg hrate.le hL.le⟩ (realIntervalLaw L)) :=
    poissonConfigurationLaw_isProbabilityMeasure _ _
  rw [hammersleyEventPrefix_law_of_initial]
  exact (poisson_uniform_eventKernel_pow_invariant L rate hL hrate n).def

end ParetoPeeling
