import ParetoPeeling.Steps.Sec3.HammersleySampledChain

/-! # Freshness of independent event locations

An iid sequence with diffuse location law almost surely avoids every point
of an independent finite initial configuration.
-/

open MeasureTheory ProbabilityTheory Set
namespace ParetoPeeling

/-- Independent diffuse event locations are almost surely fresh for every
point of an initial finite configuration. -/
theorem ae_fresh_infinitePi_locations {β : Type*} [MeasurableSpace β]
    (μ : Measure (β × FinitePointConfiguration ℝ)) [IsProbabilityMeasure μ]
    (ρ : Measure Bool) [IsProbabilityMeasure ρ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hna : ∀ x, ν {x} = 0) :
    ∀ᵐ q ∂(μ.prod (Measure.infinitePi fun _ : ℕ => ρ.prod ν)),
      ∀ i, (q.2 i).2 ∉ q.1.2.points := by
  let Q := Measure.infinitePi (fun _ : ℕ => ρ.prod ν)
  have hm : MeasurableSet {q : (β × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ) |
      ∀ i, (q.2 i).2 ∉ q.1.2.points} := by
    have heq : {q : (β × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ) |
        ∀ i, (q.2 i).2 ∉ q.1.2.points} =
        ⋂ i : ℕ, {q | (q.2 i).2 ∉ q.1.2.points} := by ext q; simp
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    have hpair : Measurable (fun q : (β × FinitePointConfiguration ℝ) × (ℕ → Bool × ℝ) =>
        (q.1.2, (q.2 i).2)) := (measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))
    exact hpair FinitePointConfiguration.measurableSet_mem.compl
  change ∀ᵐ q ∂μ.prod Q, ∀ i, (q.2 i).2 ∉ q.1.2.points
  apply (Measure.ae_prod_iff_ae_ae hm).2
  filter_upwards with a
  apply ae_all_iff.2
  intro i
  have heval : MeasurePreserving (fun Y : ℕ → Bool × ℝ => (Y i).2) Q ν :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).comp
      (measurePreserving_infinitePi_snd ρ ν)
  letI : NullSingletonClass ν := ⟨hna⟩
  exact heval.quasiMeasurePreserving.tendsto_ae (a.2.points.finite_toSet.countable.ae_notMem ν)

/-- If all sampled locations avoid an initial configuration, every update in
the chronological event list is fresh for that configuration. -/
theorem hammersleyChronologicalUpdates_fresh (A : FinitePointConfiguration ℝ)
    (n : ℕ) (times : ℕ → ℝ) (events : ℕ → Bool × ℝ)
    (hfresh : ∀ i, (events i).2 ∉ A.points) :
    ∀ x ∈ hammersleySinkUpdates ((hammersleyChronologicalEvents n times events).map
      (fun e => hammersleyEventOfData e.2)), x ∉ A.points := by
  intro x hx
  rw [← hammersleyTimedUpdatePoints_locations] at hx
  simp only [hammersleyTimedUpdatePoints, List.mem_map, List.mem_filter] at hx
  obtain ⟨z, ⟨⟨e, ⟨he, _⟩, rfl⟩, rfl⟩⟩ := hx
  rw [mem_hammersleyChronologicalEvents] at he
  obtain ⟨i, hi⟩ := he
  subst e
  simpa only [pt_one] using hfresh i

end ParetoPeeling
