import ParetoPeeling.Steps.Sec3.HammersleyCoupledSinkFamily
import ParetoPeeling.Steps.Sec3.HammersleyRayFluxVelocity

/-! # Flux limits in the coupled planar cloud

Stationary particle and sink counts on rational rays have the flux limits
needed for the second-class particle velocity argument.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The common planar cloud has measurable ordered ray and sink counts whose
flux has the stationary almost-sure limit and whose counts agree with the
actual coupled cloud almost surely. -/
theorem IsPoissonPointProcess.exists_coupledRayFlux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∃ (Nγ Nδ : ℚ → ℕ → Ω → ℕ) (Sγ Sδ : ℕ → Ω → ℕ),
      (∀ q n, Measurable (Nγ q n)) ∧ (∀ q n, Measurable (Nδ q n)) ∧
      (∀ n, Measurable (Sγ n)) ∧ (∀ n, Measurable (Sδ n)) ∧
      (∀ q n ω, Nγ q n ω ≤ Nδ q n ω) ∧ (∀ n ω, Sδ n ω ≤ Sγ n ω) ∧
      (∀ (q : ℚ), 0 ≤ (q : ℝ) → ∀ᵐ ω ∂P, Tendsto (fun n =>
        ((Nδ q n ω : ℝ) + Sδ n ω - Nγ q n ω - Sγ n ω) / ((n : ℝ) + 1)) atTop
          (𝓝 ((δ - γ) * ((q : ℝ) - 1 / (γ * δ))))) ∧
      (∀ (q : ℚ) (n : ℕ), ∀ᵐ ω ∂P,
        ∀ (hsrcA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
          (hsrcB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) δ))
          (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ))
          (hties : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ,
            ∀ r ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ, p.1 = r.1 → p = r),
          Nγ q n ω = ((hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hsrcA
              (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ) hE hties
              (hammersleyRayPosition q n + 1)).filter (fun y => y ≤ hammersleyRayPosition q n)).card ∧
          Nδ q n ω = ((hammersleyCoupledCloudUpper (hammersleyPoissonSources (Z ω) δ) hsrcB
              (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ δ) hE hties
              (hammersleyRayPosition q n + 1)).filter (fun y => y ≤ hammersleyRayPosition q n)).card) ∧
      ∀ n, ∀ᵐ ω ∂P, Sγ n ω - Sδ n ω =
        (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hδ : 0 < δ := hγ.trans hγδ
  obtain ⟨Nγ, Nδ, hmγ, hmδ, hlγ, hlδ, horder, hactual⟩ :=
    hZ.exists_coupledRayCountFamily γ δ hγ hγδ.le
  obtain ⟨Sγ, Sδ, hsγ, hsδ, hslγ, hslδ, hsorder, hsactual⟩ :=
    hZ.exists_coupledSinkCountFamily γ δ hγ hγδ.le
  refine ⟨Nγ, Nδ, Sγ, Sδ, hmγ, hmδ, hsγ, hsδ, horder, hsorder, ?_, hactual, hsactual⟩
  intro q hq
  exact poisson_stationary_flux_ae_tendsto P γ δ q hγ hδ hq (Nγ q) (Nδ q) Sγ Sδ
    (hmγ q) (hmδ q) hsγ hsδ (hlγ q hq) (hlδ q hq) hslγ hslδ

end ParetoPeeling
