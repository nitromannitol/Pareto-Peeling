import ParetoPeeling.Steps.Sec3.HammersleyPartitionEstimate
import ParetoPeeling.Steps.Sec3.HammersleyLowerMeanReduction

/-! # Reduction to finite partition lower bounds

The finite partition sums in Cator–Groeneboom (2005), Corollary 2.1(ii),
converge to the lower bound required for the longest-chain box input.
-/

open MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- The box input follows if every finite square-root partition gives its
asymptotic lower bound for the normalized mean particle count. -/
theorem longestChainBoxInput_of_hammersley_partition_lower
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Set Plane) (hZ : IsPoissonPointProcess P Z volume)
    (hpartition : ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k)) - ε ≤
        (∫ ω, (hammersleyPoissonCount (Z ω) T T : ℝ) ∂P) / T) :
    LongestChainBoxInput := by
  apply longestChainBoxInput_of_hammersley_lower_mean P Z hZ
  intro ε hε
  have hε' : 0 < ε / 2 := by linarith
  have hnear : ∀ᶠ k : ℕ in atTop,
      2 - ε / 2 < ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k) :=
    (tendsto_order.1 tendsto_sqrt_partition_sum).1 _ (by linarith)
  have hex : ∃ k : ℕ, 0 < k ∧
      2 - ε / 2 < ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k) := by
    have h := hnear.and (eventually_gt_atTop 0)
    obtain ⟨k, hk1, hk2⟩ := h.exists
    exact ⟨k, hk2, hk1⟩
  obtain ⟨k, hk, hsum⟩ := hex
  filter_upwards [hpartition k hk (ε / 2) hε'] with T hT
  linarith

end ParetoPeeling
