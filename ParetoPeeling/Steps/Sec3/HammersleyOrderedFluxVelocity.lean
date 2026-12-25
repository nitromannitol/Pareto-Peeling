import ParetoPeeling.Steps.Sec3.HammersleyFluxAlmostSure
import ParetoPeeling.Steps.Sec3.HammersleyDiscrepancyIdentity

/-! # Velocity from ordered Hammersley discrepancies

If the marked discrepancies remain ordered around a distinguished particle,
their flux signs locate that particle. Almost-sure limits of the flux on
rational rays then determine its integer-time velocity.
-/

open MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- Ordered finite discrepancies and rational-ray flux limits imply the
almost-sure velocity of the distinguished discrepancy. -/
theorem ae_tendsto_velocity_of_ordered_discrepancy_flux
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ → Ω → ℝ) (positive negative : ℕ → Ω → Finset ℝ) (v k : ℝ)
    (hv : 0 < v) (hk : 0 < k)
    (hneg : ∀ n ω y, y ∈ negative n ω → y ≤ d n ω)
    (hpos : ∀ n ω y, y ∈ positive n ω → d n ω ≤ y)
    (hflux : ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun n =>
        (hammersleyDiscrepancyFlux (positive n ω) (negative n ω)
          ((q : ℝ) * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1)) atTop
        (𝓝 (k * ((q : ℝ) - v)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 v) := by
  let F : ℚ → ℕ → Ω → ℝ := fun q n ω =>
    (hammersleyDiscrepancyFlux (positive n ω) (negative n ω)
      ((q : ℝ) * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1)
  apply ae_tendsto_velocity_of_rational_flux_signs P d v k hv hk F hflux
  · intro q hq n ω hd
    have ht : 0 < (n : ℝ) + 1 := by positivity
    apply div_nonneg _ ht.le
    exact_mod_cast (show 0 ≤ hammersleyDiscrepancyFlux (positive n ω) (negative n ω)
        ((q : ℝ) * ((n : ℝ) + 1)) by
      by_contra h
      have hh := lt_of_hammersleyDiscrepancyFlux_neg (positive n ω) (negative n ω)
        ((q : ℝ) * ((n : ℝ) + 1)) (d n ω) (hneg n ω) (lt_of_not_ge h)
      exact (not_lt_of_ge hd) hh)
  · intro q hq n ω hd
    have ht : 0 < (n : ℝ) + 1 := by positivity
    apply div_nonpos_of_nonpos_of_nonneg _ ht.le
    exact_mod_cast (show hammersleyDiscrepancyFlux (positive n ω) (negative n ω)
        ((q : ℝ) * ((n : ℝ) + 1)) ≤ 0 by
      by_contra h
      have hh := le_of_hammersleyDiscrepancyFlux_pos (positive n ω) (negative n ω)
        ((q : ℝ) * ((n : ℝ) + 1)) (d n ω) (hpos n ω) (lt_of_not_ge h)
      exact (not_le_of_gt hd) hh)

/-- A ranked discrepancy has the velocity determined by the limits of the
particle-count difference minus its rank. -/
theorem ae_tendsto_velocity_of_ranked_count_flux
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : ℕ → Ω → Finset ℝ) (d : ℕ → Ω → ℝ) (rank : ℕ → Ω → ℕ) (v k : ℝ)
    (hv : 0 < v) (hk : 0 < k) (hAB : ∀ n ω, A n ω ⊆ B n ω)
    (hrank : ∀ n ω, ((B n ω \ A n ω).filter (fun y => y ≤ d n ω)).card = rank n ω)
    (hflux : ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun n =>
        (((B n ω).filter (fun y => y ≤ (q : ℝ) * ((n : ℝ) + 1))).card -
          ((A n ω).filter (fun y => y ≤ (q : ℝ) * ((n : ℝ) + 1))).card -
          (rank n ω : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 (k * ((q : ℝ) - v)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => d n ω / ((n : ℝ) + 1)) atTop (𝓝 v) := by
  classical
  let positive : ℕ → Ω → Finset ℝ := fun n ω =>
    (B n ω \ A n ω).filter (fun y => d n ω < y)
  let negative : ℕ → Ω → Finset ℝ := fun n ω =>
    (B n ω \ A n ω).filter (fun y => y ≤ d n ω)
  apply ae_tendsto_velocity_of_ordered_discrepancy_flux P d positive negative v k hv hk
  · intro n ω y hy
    exact (Finset.mem_filter.mp hy).2
  · intro n ω y hy
    exact (Finset.mem_filter.mp hy).2.le
  · intro q hq
    filter_upwards [hflux q hq] with ω hω
    convert hω using 1
    funext n
    change (hammersleyDiscrepancyFlux
      ((B n ω \ A n ω).filter (fun y => d n ω < y))
      ((B n ω \ A n ω).filter (fun y => y ≤ d n ω)) _ : ℝ) / _ = _
    rw [hammersley_cut_discrepancy_flux (A n ω) (B n ω) (hAB n ω), hrank n ω]
    push_cast
    rfl

end ParetoPeeling
