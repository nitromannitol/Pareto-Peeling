import ParetoPeeling.Steps.Sec3.PoissonChainComplete
import ParetoPeeling.Steps.Sec3.PlanarChainConcentration
import ParetoPeeling.Proofs.Sec3.LongestChain

/-! # Complete convergence of planar chains from their mean

The complete-convergence estimate for the unit square follows from the
asymptotic mean of its longest chain.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ParetoPeeling

/-- The real value of an extended natural agrees with the real value of its
`toNat`, including at the infinite endpoint. -/
theorem enat_toReal_eq_toNat (n : ℕ∞) : (n : ℝ≥0∞).toReal = (n.toNat : ℝ) := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe n => simp

/-- Complete convergence in the planar unit square follows from convergence
of the normalized mean to `2`. -/
theorem planar_longestChain_complete_of_mean
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hsum : ∀ c : ℝ, 0 < c → Summable (fun n => Real.exp (-(c * Real.sqrt (t n)))))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set Plane)
    (hY : ∀ n, IsPoissonPointProcess P (Y n) (poissonIntensity Set.univ fun _ => t n))
    (hmean : Tendsto (fun n =>
      (∫ ω, ((longestChain (Y n ω ∩ rect 0 (pt 1 1))).toNat : ℝ) ∂P) /
        Real.sqrt (t n)) atTop (𝓝 2)) :
    ∀ ε : ℝ, 0 < ε →
      ∑' n, P {ω | ε < |(longestChain (Y n ω ∩ rect 0 (pt 1 1)) : ℝ≥0∞).toReal /
        Real.sqrt (t n) - 2|} ≠ ∞ := by
  have hm : Tendsto (fun n =>
      (∫ ω, (((Y n ω ∩ rect 0 (pt 1 1)).chainHeight CompLE).toNat : ℝ) ∂P) /
        Real.sqrt (t n)) atTop (𝓝 2) := by
    simpa only [longestChain_eq_chainHeight] using hmean
  have h := HigherDim.poisson_real_intensity_chain_complete_of_mean P Y Set.univ t ht hsum
    (fun n => (hY n).toHigherDim) (rect 0 (pt 1 1))
    (isClosed_rect _ _).measurableSet (isCompact_rect _ _).isBounded
    CompLE isClosed_compLE.measurableSet 2 (by norm_num) hm
  simpa only [enat_toReal_eq_toNat, longestChain_eq_chainHeight] using h

end ParetoPeeling
