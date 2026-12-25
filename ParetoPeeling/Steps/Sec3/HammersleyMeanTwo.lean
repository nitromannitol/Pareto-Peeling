import ParetoPeeling.Steps.Sec3.HammersleyNearCharacteristicPartition
import ParetoPeeling.Steps.Sec3.HammersleyLowerMeanReduction
import ParetoPeeling.Proofs.Sec1.PoissonLocallyFinite

/-! # The planar Hammersley constant

The square-root partition lower bounds and stationary upper bound give the
expected planar longest-chain constant `2`.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- The mean source-free square count is monotone in the square size. -/
theorem IsPoissonPointProcess.hammersleyCount_mean_mono
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) :
    Monotone (fun T : ℝ => ∫ ω, (hammersleyPoissonCount (Z ω) T T : ℝ) ∂P) := by
  intro t s hts
  apply integral_mono_ae (poisson_hammersleyCount_integrable P Z hZ t t).2
    (poisson_hammersleyCount_integrable P Z hZ s s).2
  have hsub : rect 0 (pt t t) ⊆ rect 0 (pt s s) := by
    intro z hz
    simp only [rect, PiLp.zero_apply, pt_zero, pt_one, Set.mem_setOf_eq] at hz ⊢
    exact ⟨hz.1, hz.2.1.trans hts, hz.2.2.1, hz.2.2.2.trans hts⟩
  have hfinite := hZ.ae_finite_inter (isClosed_rect 0 (pt s s)).measurableSet
    (isCompact_rect 0 (pt s s)).measure_lt_top
  filter_upwards [poisson_hammersleyCount_eq_longestChain_ae P Z hZ t t,
    poisson_hammersleyCount_eq_longestChain_ae P Z hZ s s, hfinite] with ω ht hs hfin
  rw [ht, hs]
  have htop : longestChain (Z ω ∩ rect 0 (pt s s)) ≠ ⊤ := by
    have hle : longestChain (Z ω ∩ rect 0 (pt s s)) ≤ (Z ω ∩ rect 0 (pt s s)).encard :=
      iSup_le fun _ => iSup_le fun hC => iSup_le fun _ => Set.encard_le_encard hC
    exact (hle.trans_lt hfin.encard_lt_top).ne
  have hle := ENat.toNat_le_toNat (longestChain_mono (Set.inter_subset_inter_right (Z ω) hsub)) htop
  exact_mod_cast hle

/-- The normalized expected square count tends to `2` along integer scales. -/
theorem IsPoissonPointProcess.tendsto_hammersleyCount_mean_integer
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) :
    Tendsto (fun n : ℕ =>
      (∫ ω, (hammersleyPoissonCount (Z ω) ((n : ℝ) + 1) ((n : ℝ) + 1) : ℝ) ∂P) /
        ((n : ℝ) + 1)) atTop (𝓝 2) := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  apply tendsto_order.2
  constructor
  · intro a ha
    have hnear : ∀ᶠ k : ℕ in atTop,
        a < ∑ i ∈ Finset.range k, 1 / Real.sqrt (((i : ℝ) + 1) * k) :=
      (tendsto_order.1 tendsto_sqrt_partition_sum).1 a ha
    obtain ⟨k, hk1, hk2⟩ := (hnear.and (eventually_gt_atTop 0)).exists
    exact hZ.eventually_sqrt_partition_lower_mean_integer k hk2 a hk1
  · intro b hb
    filter_upwards [] with n
    have h := poisson_hammersleyCount_normalized_mean_le_two P Z hZ
      (show 0 < (n : ℝ) + 1 by positivity)
    linarith

/-- The normalized expected square count tends to `2` at real scales. -/
theorem IsPoissonPointProcess.tendsto_hammersleyCount_mean_two
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) :
    Tendsto (fun T : ℝ => (∫ ω, (hammersleyPoissonCount (Z ω) T T : ℝ) ∂P) / T)
      atTop (𝓝 2) := by
  exact tendsto_div_atTop_of_monotone_integer _ 2 (hZ.hammersleyCount_mean_mono.monotoneOn _)
    hZ.tendsto_hammersleyCount_mean_integer

/-- Calder's complete-convergence input for planar Poisson longest chains. -/
theorem longestChainBoxInput_holds : LongestChainBoxInput := by
  obtain ⟨Ω, mΩ, P, hP, Z, hZ⟩ :=
    exists_isPoissonPointProcess_of_locallyFinite (volume : Measure Plane) (fun x => measure_singleton x)
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure P := hP
  exact longestChainBoxInput_of_hammersley_mean P Z hZ hZ.tendsto_hammersleyCount_mean_two

end ParetoPeeling
