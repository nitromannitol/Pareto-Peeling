import ParetoPeeling.Steps.Sec3.HammersleyRayFluxVelocity

/-! # Velocity from almost-sure flux signs

The flux signs need only hold on a probability-one event, as is natural for
Poisson cloud constructions.
-/

open MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Almost-sure rational-ray flux limits and almost-sure ordering signs
imply the velocity of a marked trajectory. -/
theorem ae_tendsto_velocity_of_ae_rational_flux_signs {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ → Ω → ℝ) (v k : ℝ)
    (hv : 0 < v) (hk : 0 < k) (F : ℚ → ℕ → Ω → ℝ)
    (hF : ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun n => F q n ω) atTop (𝓝 (k * ((q : ℝ) - v))))
    (hlo : ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ᵐ ω ∂P, ∀ (n : ℕ),
      d n ω ≤ (q : ℝ) * ((n : ℝ) + 1) → 0 ≤ F q n ω)
    (hhi : ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ᵐ ω ∂P, ∀ (n : ℕ),
      (q : ℝ) * ((n : ℝ) + 1) < d n ω → F q n ω ≤ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 v) := by
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) →
      Tendsto (fun n => F q n ω) atTop (𝓝 (k * ((q : ℝ) - v))) ∧
      (∀ (n : ℕ), d n ω ≤ (q : ℝ) * ((n : ℝ) + 1) → 0 ≤ F q n ω) ∧
      (∀ (n : ℕ), (q : ℝ) * ((n : ℝ) + 1) < d n ω → F q n ω ≤ 0) := by
    apply ae_all_iff.2
    intro q
    by_cases hq : 0 ≤ (q : ℝ)
    · filter_upwards [hF q hq, hlo q hq, hhi q hq] with ω hf hl hh _
      exact ⟨hf, hl, hh⟩
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hall] with ω hω
  apply tendsto_order.2
  constructor
  · intro a ha
    have hm : max a 0 < v := max_lt ha hv
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hm
    have hq0 : 0 ≤ (q : ℝ) := (lt_of_le_of_lt (le_max_right a 0) hqlo).le
    have hqa : a < (q : ℝ) := lt_of_le_of_lt (le_max_left a 0) hqlo
    have hneg : k * ((q : ℝ) - v) < 0 := mul_neg_of_pos_of_neg hk (sub_neg.mpr hqhi)
    have hsign : ∀ᶠ n in atTop, F q n ω < 0 := (tendsto_order.1 (hω q hq0).1).2 0 hneg
    filter_upwards [hsign] with n hn
    have ht : 0 < (n : ℝ) + 1 := by positivity
    have hlt : (q : ℝ) * ((n : ℝ) + 1) < d n ω := by
      by_contra h
      exact (not_le_of_gt hn) ((hω q hq0).2.1 n (le_of_not_gt h))
    exact hqa.trans ((lt_div_iff₀ ht).2 hlt)
  · intro b hb
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hb
    have hq0 : 0 ≤ (q : ℝ) := (hv.trans hqlo).le
    have hpos : 0 < k * ((q : ℝ) - v) := mul_pos hk (sub_pos.mpr hqlo)
    have hsign : ∀ᶠ n in atTop, 0 < F q n ω := (tendsto_order.1 (hω q hq0).1).1 0 hpos
    filter_upwards [hsign] with n hn
    have ht : 0 < (n : ℝ) + 1 := by positivity
    have hle : d n ω ≤ (q : ℝ) * ((n : ℝ) + 1) := by
      by_contra h
      exact (not_le_of_gt hn) ((hω q hq0).2.2 n (lt_of_not_ge h))
    exact ((div_le_iff₀ ht).2 hle).trans_lt hqhi

end ParetoPeeling
