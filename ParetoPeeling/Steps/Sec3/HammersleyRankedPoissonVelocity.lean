import ParetoPeeling.Steps.Sec3.HammersleyOrderedFluxVelocity

/-! # Velocity of a ranked stationary discrepancy

The stationary Poisson marginal laws, sink thinning, and the rank identity
imply the velocity of the ranked discrepancy along integer times.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace ParetoPeeling

/-- The ranked discrepancy has velocity `1 / (γ * δ)` when its rank is
the difference of the two sink counts and the four count marginals are
stationary Poisson laws. -/
theorem ae_tendsto_ranked_poisson_velocity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ)
    (A B : ℕ → Ω → Finset ℝ) (d : ℕ → Ω → ℝ) (Sγ Sδ : ℕ → Ω → ℕ)
    (hAB : ∀ n ω, A n ω ⊆ B n ω) (hS : ∀ n ω, Sδ n ω ≤ Sγ n ω)
    (hrank : ∀ n ω, ((B n ω \ A n ω).filter (fun y => y ≤ d n ω)).card =
      Sγ n ω - Sδ n ω)
    (hNγ : ∀ (q : ℚ) n, Measurable (fun ω =>
      ((A n ω).filter (fun y => y ≤ (q : ℝ) * ((n : ℝ) + 1))).card))
    (hNδ : ∀ (q : ℚ) n, Measurable (fun ω =>
      ((B n ω).filter (fun y => y ≤ (q : ℝ) * ((n : ℝ) + 1))).card))
    (hSγ : ∀ n, Measurable (Sγ n)) (hSδ : ∀ n, Measurable (Sδ n))
    (hlawNγ : ∀ (q : ℚ) (hq : 0 ≤ (q : ℝ)) n, P.map (fun ω =>
      ((A n ω).filter (fun y => y ≤ (q : ℝ) * ((n : ℝ) + 1))).card) =
      poissonMeasure ⟨(γ * q) * ((n : ℝ) + 1), mul_nonneg (mul_nonneg hγ.le hq) (by positivity)⟩)
    (hlawNδ : ∀ (q : ℚ) (hq : 0 ≤ (q : ℝ)) n, P.map (fun ω =>
      ((B n ω).filter (fun y => y ≤ (q : ℝ) * ((n : ℝ) + 1))).card) =
      poissonMeasure ⟨(δ * q) * ((n : ℝ) + 1),
        mul_nonneg (mul_nonneg (le_of_lt (hγ.trans hγδ)) hq) (by positivity)⟩)
    (hlawSγ : ∀ n, P.map (Sγ n) =
      poissonMeasure ⟨(1 / γ) * ((n : ℝ) + 1), mul_nonneg (one_div_nonneg.mpr hγ.le) (by positivity)⟩)
    (hlawSδ : ∀ n, P.map (Sδ n) =
      poissonMeasure ⟨(1 / δ) * ((n : ℝ) + 1),
        mul_nonneg (one_div_nonneg.mpr (le_of_lt (hγ.trans hγδ))) (by positivity)⟩) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 (1 / (γ * δ))) := by
  classical
  have hδ : 0 < δ := hγ.trans hγδ
  have hv : 0 < 1 / (γ * δ) := one_div_pos.mpr (mul_pos hγ hδ)
  have hk : 0 < δ - γ := sub_pos.mpr hγδ
  apply ae_tendsto_velocity_of_ranked_count_flux P A B d (fun n ω => Sγ n ω - Sδ n ω)
    (1 / (γ * δ)) (δ - γ) hv hk hAB hrank
  intro q hq
  let Nγ : ℕ → Ω → ℕ := fun n ω =>
    ((A n ω).filter (fun y => y ≤ (q : ℝ) * ((n : ℝ) + 1))).card
  let Nδ : ℕ → Ω → ℕ := fun n ω =>
    ((B n ω).filter (fun y => y ≤ (q : ℝ) * ((n : ℝ) + 1))).card
  have h := poisson_stationary_flux_ae_tendsto P γ δ q hγ hδ hq Nγ Nδ Sγ Sδ
    (hNγ q) (hNδ q) hSγ hSδ (hlawNγ q hq) (hlawNδ q hq) hlawSγ hlawSδ
  filter_upwards [h] with ω hω
  convert hω using 1
  funext n
  change (((Nδ n ω : ℝ) - (Nγ n ω : ℝ) - (Sγ n ω - Sδ n ω : ℕ)) /
    ((n : ℝ) + 1)) = _
  rw [Nat.cast_sub (hS n ω)]
  ring

end ParetoPeeling
