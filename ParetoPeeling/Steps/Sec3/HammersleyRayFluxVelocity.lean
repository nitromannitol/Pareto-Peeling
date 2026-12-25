import ParetoPeeling.Steps.Sec3.HammersleyFluxAlmostSure

/-! # Velocity from ray-indexed stationary flux

Stationary counts at each rational ray and the ordered-discrepancy flux
signs determine the velocity of a distinguished particle.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace ParetoPeeling

/-- Poisson particle and sink counts on each rational ray, together with
flux signs around a marked trajectory, give its almost-sure velocity. -/
theorem ae_tendsto_velocity_of_ray_poisson_flux {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ)
    (d : ℕ → Ω → ℝ) (Nγ Nδ : ℚ → ℕ → Ω → ℕ) (Sγ Sδ : ℕ → Ω → ℕ)
    (hNγ : ∀ q n, Measurable (Nγ q n)) (hNδ : ∀ q n, Measurable (Nδ q n))
    (hSγ : ∀ n, Measurable (Sγ n)) (hSδ : ∀ n, Measurable (Sδ n))
    (hlawNγ : ∀ (q : ℚ) (hq : 0 ≤ (q : ℝ)) n, P.map (Nγ q n) =
      poissonMeasure ⟨(γ * q) * ((n : ℝ) + 1), mul_nonneg (mul_nonneg hγ.le hq) (by positivity)⟩)
    (hlawNδ : ∀ (q : ℚ) (hq : 0 ≤ (q : ℝ)) n, P.map (Nδ q n) =
      poissonMeasure ⟨(δ * q) * ((n : ℝ) + 1),
        mul_nonneg (mul_nonneg (hγ.trans hγδ).le hq) (by positivity)⟩)
    (hlawSγ : ∀ n, P.map (Sγ n) =
      poissonMeasure ⟨(1 / γ) * ((n : ℝ) + 1), mul_nonneg (one_div_nonneg.mpr hγ.le) (by positivity)⟩)
    (hlawSδ : ∀ n, P.map (Sδ n) =
      poissonMeasure ⟨(1 / δ) * ((n : ℝ) + 1),
        mul_nonneg (one_div_nonneg.mpr (hγ.trans hγδ).le) (by positivity)⟩)
    (hlo : ∀ (q : ℚ), 0 ≤ (q : ℝ) → ∀ (n : ℕ) (ω : Ω),
      d n ω ≤ (q : ℝ) * ((n : ℝ) + 1) →
      0 ≤ (Nδ q n ω : ℝ) + Sδ n ω - Nγ q n ω - Sγ n ω)
    (hhi : ∀ (q : ℚ), 0 ≤ (q : ℝ) → ∀ (n : ℕ) (ω : Ω),
      (q : ℝ) * ((n : ℝ) + 1) < d n ω →
      (Nδ q n ω : ℝ) + Sδ n ω - Nγ q n ω - Sγ n ω ≤ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 (1 / (γ * δ))) := by
  have hδ : 0 < δ := hγ.trans hγδ
  have hv : 0 < 1 / (γ * δ) := one_div_pos.mpr (mul_pos hγ hδ)
  have hk : 0 < δ - γ := sub_pos.mpr hγδ
  let F : ℚ → ℕ → Ω → ℝ := fun q n ω =>
    ((Nδ q n ω : ℝ) + Sδ n ω - Nγ q n ω - Sγ n ω) / ((n : ℝ) + 1)
  apply ae_tendsto_velocity_of_rational_flux_signs P d (1 / (γ * δ)) (δ - γ) hv hk F
  · intro q hq
    exact poisson_stationary_flux_ae_tendsto P γ δ q hγ hδ hq (Nγ q) (Nδ q) Sγ Sδ
      (hNγ q) (hNδ q) hSγ hSδ (hlawNγ q hq) (hlawNδ q hq) hlawSγ hlawSδ
  · intro q hq n ω hd
    exact div_nonneg (hlo q hq n ω hd) (by positivity)
  · intro q hq n ω hd
    exact div_nonpos_of_nonpos_of_nonneg (hhi q hq n ω hd) (by positivity)

end ParetoPeeling
