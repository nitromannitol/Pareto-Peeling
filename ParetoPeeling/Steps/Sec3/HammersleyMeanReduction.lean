import ParetoPeeling.Steps.Sec3.HammersleyPoissonCount
import ParetoPeeling.Steps.Sec3.PlanarChainMeanScaling

/-! # Reduction to the Hammersley mean

The rectangular longest-chain input follows from the limiting mean count of
the empty-start Hammersley process on expanding squares.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace ParetoPeeling

/-- The expected particle count agrees with the expected longest chain. -/
theorem poisson_hammersleyCount_mean_eq
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Set Plane)
    (hZ : IsPoissonPointProcess P Z volume) (T r : ℝ) :
    (∫ ω, (hammersleyPoissonCount (Z ω) T r : ℝ) ∂P) =
      ∫ ω, ((longestChain (Z ω ∩ rect 0 (pt T r))).toNat : ℝ) ∂P := by
  apply integral_congr_ae
  filter_upwards [poisson_hammersleyCount_eq_longestChain_ae P Z hZ T r] with ω hω
  exact congrArg (fun n : ℕ => (n : ℝ)) hω

/-- The longest-chain box input follows from a mean limit for the empty-start
Hammersley particle count in one unit-intensity Poisson cloud. -/
theorem longestChainBoxInput_of_hammersley_mean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Set Plane) (hZ : IsPoissonPointProcess P Z volume)
    (hmean : Tendsto (fun T : ℝ =>
      (∫ ω, (hammersleyPoissonCount (Z ω) T T : ℝ) ∂P) / T)
      atTop (𝓝 2)) : LongestChainBoxInput := by
  apply longestChainBoxInput_of_unit_mean P Z hZ
  have heq : (fun T : ℝ =>
      (∫ ω, (hammersleyPoissonCount (Z ω) T T : ℝ) ∂P) / T) =
      fun T : ℝ =>
        (∫ ω, ((longestChain (Z ω ∩ rect 0 (pt T T))).toNat : ℝ) ∂P) / T := by
    funext T
    rw [poisson_hammersleyCount_mean_eq P Z hZ T T]
  rwa [← heq]

end ParetoPeeling
