import ParetoPeeling.Steps.Sec3.PlanarChainComplete
import ParetoPeeling.Steps.Sec3.PlanarChainScaling
import ParetoPeeling.Steps.Sec3.PoissonRealScaling
import ParetoPeeling.Proofs.Sec3.NDSConsistency

/-! # Mean scaling for planar Poisson chains

The expected longest chain in a unit square at intensity `t` is the expected
longest chain of a unit-intensity cloud in the square of side `sqrt t`.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ParetoPeeling

/-- A two-dimensional Poisson process satisfies the planar count definition. -/
theorem HigherDim.IsPoissonPointProcess.toPlane
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set Plane} {μ : Measure Plane}
    (hX : HigherDim.IsPoissonPointProcess P X μ) : ParetoPeeling.IsPoissonPointProcess P X μ :=
  ⟨hX.measurable_encard_inter, hX.hasLaw_encard_inter, hX.iIndepFun_encard_inter⟩

/-- Expected planar chain lengths agree after scaling the intensity and square. -/
theorem poisson_planar_longestChain_mean_scale
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (Y : Ω → Set Plane) (Z : Ω' → Set Plane) {t : ℝ} (ht : 0 < t)
    (hY : IsPoissonPointProcess P Y (poissonIntensity Set.univ fun _ => t))
    (hZ : IsPoissonPointProcess P' Z volume) :
    (∫ ω, ((longestChain (Y ω ∩ rect 0 (pt 1 1))).toNat : ℝ) ∂P) =
      ∫ ω, ((longestChain (Z ω ∩ rect 0 (pt (Real.sqrt t) (Real.sqrt t)))).toNat : ℝ) ∂P' := by
  let c := Real.sqrt t
  have hc : 0 < c := Real.sqrt_pos.2 ht
  let Y' : Ω → Set Plane := fun ω => (fun x : Plane => c • x) '' Y ω
  have hY' : IsPoissonPointProcess P Y' volume :=
    (HigherDim.poisson_scale_sqrt_to_unit ht hY.toHigherDim).toPlane
  let S := rect 0 (pt c c)
  have hS : MeasurableSet S := (isClosed_rect _ _).measurableSet
  have hLaw := lemma31LawStep_holds Ω P Y' Ω' P' Z volume hY' hZ
    (fun a b => (isCompact_rect a b).measure_lt_top) S hS
  have hmean := (hLaw.comp (Measurable.of_discrete : Measurable (fun k : ℕ∞ => (k.toNat : ℝ)))).integral_eq
  calc
    _ = ∫ ω, ((longestChain (Y' ω ∩ S)).toNat : ℝ) ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        simp only [Y', S, longestChain_smul_unitSquare hc]
    _ = _ := hmean

/-- The planar longest-chain input follows from the mean limit for one
unit-intensity Poisson cloud on expanding squares. -/
theorem longestChainBoxInput_of_unit_mean
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : Ω' → Set Plane) (hZ : IsPoissonPointProcess P' Z volume)
    (hmean : Tendsto (fun T : ℝ =>
      (∫ ω, ((longestChain (Z ω ∩ rect 0 (pt T T))).toNat : ℝ) ∂P') / T)
      atTop (𝓝 2)) : LongestChainBoxInput := by
  intro t _ ht hsum Ω _ P _ Y hY ε hε
  have hsqrt : Tendsto (fun n => Real.sqrt (t n)) atTop atTop := by
    apply HigherDim.tendsto_sqrt_of_summable_exp t
    simpa only [one_mul] using hsum 1 zero_lt_one
  have hYmean : Tendsto (fun n =>
      (∫ ω, ((longestChain (Y n ω ∩ rect 0 (pt 1 1))).toNat : ℝ) ∂P) /
        Real.sqrt (t n)) atTop (𝓝 2) := by
    have heq : (fun n =>
        (∫ ω, ((longestChain (Y n ω ∩ rect 0 (pt 1 1))).toNat : ℝ) ∂P) /
          Real.sqrt (t n)) = fun n =>
        (∫ ω, ((longestChain (Z ω ∩ rect 0 (pt (Real.sqrt (t n)) (Real.sqrt (t n))))).toNat : ℝ) ∂P') /
          Real.sqrt (t n) := by
      funext n
      rw [poisson_planar_longestChain_mean_scale P P' (Y n) Z (ht n) (hY n) hZ]
    rw [heq]
    exact hmean.comp hsqrt
  exact planar_longestChain_complete_of_mean t ht hsum P Y hY hYmean ε hε

end ParetoPeeling
