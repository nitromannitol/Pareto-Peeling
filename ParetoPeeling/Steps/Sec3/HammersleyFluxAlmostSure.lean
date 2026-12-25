import ParetoPeeling.Steps.Sec3.PoissonCountComplete

/-! # Almost-sure stationary flux limit

The stationary particle and sink count laws give the flux limit along integer
times, irrespective of dependence between the coupled counts.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace ParetoPeeling

/-- The four stationary Poisson marginals imply the almost-sure flux limit
of Cator–Groeneboom's coupling along integer times. -/
theorem poisson_stationary_flux_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (γ δ x : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) (hx : 0 ≤ x)
    (Nγ Nδ Sγ Sδ : ℕ → Ω → ℕ)
    (hNγ : ∀ n, Measurable (Nγ n)) (hNδ : ∀ n, Measurable (Nδ n))
    (hSγ : ∀ n, Measurable (Sγ n)) (hSδ : ∀ n, Measurable (Sδ n))
    (hlawNγ : ∀ n, P.map (Nγ n) =
      poissonMeasure ⟨(γ * x) * ((n : ℝ) + 1), mul_nonneg (mul_nonneg hγ.le hx) (by positivity)⟩)
    (hlawNδ : ∀ n, P.map (Nδ n) =
      poissonMeasure ⟨(δ * x) * ((n : ℝ) + 1), mul_nonneg (mul_nonneg hδ.le hx) (by positivity)⟩)
    (hlawSγ : ∀ n, P.map (Sγ n) =
      poissonMeasure ⟨(1 / γ) * ((n : ℝ) + 1), mul_nonneg (one_div_nonneg.mpr hγ.le) (by positivity)⟩)
    (hlawSδ : ∀ n, P.map (Sδ n) =
      poissonMeasure ⟨(1 / δ) * ((n : ℝ) + 1), mul_nonneg (one_div_nonneg.mpr hδ.le) (by positivity)⟩) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      ((Nδ n ω : ℝ) + (Sδ n ω : ℝ) - (Nγ n ω : ℝ) - (Sγ n ω : ℝ)) /
        ((n : ℝ) + 1)) atTop (𝓝 ((δ - γ) * (x - 1 / (γ * δ)))) := by
  have hnγ := poisson_normalized_ae_tendsto P Nγ (γ * x) (mul_nonneg hγ.le hx) hNγ hlawNγ
  have hnδ := poisson_normalized_ae_tendsto P Nδ (δ * x) (mul_nonneg hδ.le hx) hNδ hlawNδ
  have hsγ := poisson_normalized_ae_tendsto P Sγ (1 / γ) (one_div_nonneg.mpr hγ.le) hSγ hlawSγ
  have hsδ := poisson_normalized_ae_tendsto P Sδ (1 / δ) (one_div_nonneg.mpr hδ.le) hSδ hlawSδ
  filter_upwards [hnγ, hnδ, hsγ, hsδ] with ω h1 h2 h3 h4
  have h := (h2.add h4).sub (h1.add h3)
  convert h using 1
  · funext n
    ring
  · have hg : γ ≠ 0 := ne_of_gt hγ
    have hd : δ ≠ 0 := ne_of_gt hδ
    field_simp
    ring

/-- Almost-sure flux limits at rational positive cutoffs, together with the
ordering of the distinguished discrepancy, imply its integer-time velocity.
The countable family of cutoffs is placed on one probability-one event. -/
theorem ae_tendsto_velocity_of_rational_flux_signs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ → Ω → ℝ) (v k : ℝ)
    (hv : 0 < v) (hk : 0 < k) (F : ℚ → ℕ → Ω → ℝ)
    (hF : ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun n => F q n ω) atTop (𝓝 (k * ((q : ℝ) - v))))
    (hlo : ∀ (q : ℚ), 0 ≤ (q : ℝ) → ∀ (n : ℕ) ω,
      d n ω ≤ (q : ℝ) * ((n : ℝ) + 1) → 0 ≤ F q n ω)
    (hhi : ∀ (q : ℚ), 0 ≤ (q : ℝ) → ∀ (n : ℕ) ω,
      (q : ℝ) * ((n : ℝ) + 1) < d n ω → F q n ω ≤ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 v) := by
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) →
      Tendsto (fun n => F q n ω) atTop (𝓝 (k * ((q : ℝ) - v))) := by
    apply ae_all_iff.2
    intro q
    by_cases hq : 0 ≤ (q : ℝ)
    · filter_upwards [hF q hq] with ω hω _
      exact hω
    · exact Eventually.of_forall fun ω h => (hq h).elim
  filter_upwards [hall] with ω hω
  apply tendsto_order.2
  constructor
  · intro a ha
    have hm : max a 0 < v := max_lt ha hv
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hm
    have hq0 : 0 ≤ (q : ℝ) := (lt_of_le_of_lt (le_max_right a 0) hqlo).le
    have hqa : a < (q : ℝ) := lt_of_le_of_lt (le_max_left a 0) hqlo
    have hneg : k * ((q : ℝ) - v) < 0 := mul_neg_of_pos_of_neg hk (sub_neg.mpr hqhi)
    have hsign : ∀ᶠ n in atTop, F q n ω < 0 := (tendsto_order.1 (hω q hq0)).2 0 hneg
    filter_upwards [hsign] with n hn
    have ht : 0 < (n : ℝ) + 1 := by positivity
    have hlt : (q : ℝ) * ((n : ℝ) + 1) < d n ω := by
      by_contra h
      exact (not_le_of_gt hn) (hlo q hq0 n ω (le_of_not_gt h))
    exact hqa.trans ((lt_div_iff₀ ht).2 hlt)
  · intro b hb
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hb
    have hq0 : 0 ≤ (q : ℝ) := (hv.trans hqlo).le
    have hpos : 0 < k * ((q : ℝ) - v) := mul_pos hk (sub_pos.mpr hqlo)
    have hsign : ∀ᶠ n in atTop, 0 < F q n ω := (tendsto_order.1 (hω q hq0)).1 0 hpos
    filter_upwards [hsign] with n hn
    have ht : 0 < (n : ℝ) + 1 := by positivity
    have hle : d n ω ≤ (q : ℝ) * ((n : ℝ) + 1) := by
      by_contra h
      exact (not_le_of_gt hn) (hhi q hq0 n ω (lt_of_not_ge h))
    exact ((div_le_iff₀ ht).2 hle).trans_lt hqhi

end ParetoPeeling
