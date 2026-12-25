import ParetoPeeling.Steps.Thm81.RealPeelingLimits

/-! Exterior values of the upper and lower half-relaxed limits. -/

open Set Filter MeasureTheory ProbabilityTheory Topology

namespace ParetoPeeling.HigherDim

/-- Eventual support in the closure of an efficient domain forces both
half-relaxed limits to vanish on its open exterior. -/
theorem peeling_halfRelaxedLimits_eq_zero_of_eventual_support {d : ℕ}
    {U : Set (Space d)} (hEff : IsParetoEfficient linfNorm U)
    (A : ℕ → Set (Space d)) (hA : ∀ᶠ n in atTop, A n ⊆ closure U)
    {x : Space d} (hx : x ∉ closure U) :
    upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (A n)) x = 0 ∧
    lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (A n)) x = 0 := by
  let u : ℕ → Space d → ℝ := fun n => rescaledHeight linfNorm n (A n)
  have hu : ∀ n y, 0 ≤ u n y := by
    intro n y
    dsimp [u, rescaledHeight, heightReal]
    positivity
  have hl : 0 ≤ lowerHalfRelaxedLimit u x := lowerHalfRelaxedLimit_nonneg hu x
  have hm := lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x
  have hmem : (closure U)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  have hbound : ∀ᶠ n in atTop, ∀ y ∈ (closure U)ᶜ, u n y ≤ 0 := by
    filter_upwards [hA] with n hn y hy
    have hnot : y ∉ U := fun hyU => hy (subset_closure hyU)
    rw [show u n y = 0 from rescaledHeight_eq_zero_outside_efficient hEff hn hnot n]
  have hu0 : upperHalfRelaxedLimit u x ≤ 0 := by
    simpa only [EReal.coe_zero] using upperHalfRelaxedLimit_le_of_eventually_on_nhds u hmem hbound
  exact ⟨le_antisymm hu0 (hl.trans hm), le_antisymm (hm.trans hu0) hl⟩

/-- Bounded-domain Poisson peeling has zero upper and lower half-relaxed
limits outside the domain closure on one probability-one event. -/
theorem poisson_ae_peeling_halfRelaxedLimits_eq_zero_outside_closure {d : ℕ}
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    (hEff : IsParetoEfficient linfNorm U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ x ∉ closure U,
      upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x = 0 ∧
      lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x = 0 := by
  filter_upwards [poisson_ae_all_finite_subset hU hbd X hX] with ω hω x hx
  apply peeling_halfRelaxedLimits_eq_zero_of_eventual_support hEff (fun n => X n ω) ?_ hx
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hω n hn).2.trans subset_closure

end ParetoPeeling.HigherDim
