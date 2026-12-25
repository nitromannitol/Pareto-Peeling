import ParetoPeeling.Steps.Sec3.HammersleyClosedBoxUpperMean
import ParetoPeeling.Steps.Sec3.HammersleyMeanReduction

/-! # Reduction to the lower mean bound

The stationary upper bound leaves only the asymptotic lower bound for the
empty-start particle count in the unit-intensity square.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace ParetoPeeling

/-- The normalized mean empty-start particle count in a positive square is
at most `2`. -/
theorem poisson_hammersleyCount_normalized_mean_le_two
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Set Plane) (hZ : IsPoissonPointProcess P Z volume) {T : ℝ} (hT : 0 < T) :
    (∫ ω, (hammersleyPoissonCount (Z ω) T T : ℝ) ∂P) / T ≤ 2 := by
  rw [poisson_hammersleyCount_mean_eq P Z hZ T T, div_le_iff₀ hT]
  have h := poisson_planar_chain_mean_rect_le P Z hZ T T 1 hT hT zero_lt_one
  simpa only [one_mul, div_one, two_mul] using h

/-- The longest-chain box input follows from the lower bound on the
normalized mean, since the matching upper bound is universal. -/
theorem longestChainBoxInput_of_hammersley_lower_mean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Set Plane) (hZ : IsPoissonPointProcess P Z volume)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      2 - ε ≤ (∫ ω, (hammersleyPoissonCount (Z ω) T T : ℝ) ∂P) / T) :
    LongestChainBoxInput := by
  apply longestChainBoxInput_of_hammersley_mean P Z hZ
  apply tendsto_order.2
  constructor
  · intro a ha
    have hε : 0 < (2 - a) / 2 := by linarith
    filter_upwards [hlower ((2 - a) / 2) hε] with T hT
    linarith
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h := poisson_hammersleyCount_normalized_mean_le_two P Z hZ hT
    linarith

end ParetoPeeling
