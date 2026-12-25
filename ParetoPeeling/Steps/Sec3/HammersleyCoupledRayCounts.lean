import ParetoPeeling.Steps.Sec3.HammersleyCoupledNested

/-! # Coupled stationary counts on a ray

A common planar cloud supplies nested stationary configurations whose counts
on any fixed nonnegative ray have the corresponding Poisson laws.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- At a fixed time and nonnegative ray, measurable particle counts have
the two stationary Poisson laws and agree with the coupled cloud counts. -/
theorem IsPoissonPointProcess.exists_coupledRayCounts
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (T x γ δ : ℝ)
    (hT : 0 < T) (hx : 0 ≤ x) (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    ∃ Nγ Nδ : Ω → ℕ, Measurable Nγ ∧ Measurable Nδ ∧
      P.map Nγ = poissonMeasure ⟨γ * x, mul_nonneg hγ.le hx⟩ ∧
      P.map Nδ = poissonMeasure ⟨δ * x, mul_nonneg (hγ.trans_le hγδ).le hx⟩ ∧
      (∀ ω, Nγ ω ≤ Nδ ω) ∧
      ∀ᵐ ω ∂P, ∀ (hsrcA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (hsrcB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
        (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) T γ δ))
        (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ,
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) T γ δ, p.1 = q.1 → p = q),
        Nγ ω = ((hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
            (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties (x + 1)).filter (fun y => y ≤ x)).card ∧
        Nδ ω = ((hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
            (hammersleyCoupledPoissonEvents (Z ω) T γ δ) hE hties (x + 1)).filter (fun y => y ≤ x)).card := by
  have hL : 0 < x + 1 := by linarith
  have hxL : x ≤ x + 1 := by linarith
  obtain ⟨A, B, hA, hB, hAlaw, hBlaw, hAB, hpts⟩ :=
    hZ.exists_globallyNested_coupledStationaryConfigurations T (x + 1) γ δ hT hL hγ hγδ
  let Nγ : Ω → ℕ := fun ω => (A ω).count (Iic x)
  let Nδ : Ω → ℕ := fun ω => (B ω).count (Iic x)
  have hmγ : Measurable Nγ := (FinitePointConfiguration.measurable_count measurableSet_Iic).comp hA
  have hmδ : Measurable Nδ := (FinitePointConfiguration.measurable_count measurableSet_Iic).comp hB
  have hlawγ : P.map Nγ = poissonMeasure ⟨γ * x, mul_nonneg hγ.le hx⟩ :=
    poisson_stationaryConfiguration_count_Iic_law P A hA (x + 1) γ x hL hγ.le hx hxL hAlaw
  have hlawδ : P.map Nδ = poissonMeasure ⟨δ * x, mul_nonneg (hγ.trans_le hγδ).le hx⟩ :=
    poisson_stationaryConfiguration_count_Iic_law P B hB (x + 1) δ x hL (hγ.trans_le hγδ).le hx hxL hBlaw
  refine ⟨Nγ, Nδ, hmγ, hmδ, hlawγ, hlawδ, ?_, ?_⟩
  · intro ω
    exact Finset.card_le_card (Finset.filter_subset_filter (fun y => y ≤ x) (hAB ω))
  · filter_upwards [hpts] with ω hω
    intro hsrcA hsrcB hE hties
    obtain ⟨ha, hb⟩ := hω hsrcA hsrcB hE hties
    simp only [Nγ, Nδ, FinitePointConfiguration.count, mem_Iic, ha, hb]
    exact ⟨trivial, trivial⟩

end ParetoPeeling
