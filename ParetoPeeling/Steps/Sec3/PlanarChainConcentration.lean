import ParetoPeeling.Steps.Sec3.PoissonRealIntensityConcentration
import ParetoPeeling.Defs.NDS

/-! # Concentration of planar longest chains

The planar longest-chain definition agrees with chain height, allowing the
real-intensity Poisson concentration bounds to be applied to planar clouds.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling

/-- The planar longest chain is the chain height for the componentwise order. -/
theorem longestChain_eq_chainHeight (A : Set Plane) :
    longestChain A = A.chainHeight CompLE := by
  apply le_antisymm
  · refine iSup_le fun C => iSup_le fun hC => iSup_le fun hc => ?_
    exact Set.encard_le_chainHeight_of_isChain A C hC hc
  · refine iSup_le fun C => ?_
    exact le_iSup_of_le C.val (le_iSup_of_le C.property.1 (le_iSup_of_le C.property.2 le_rfl))

/-- The componentwise order is a closed relation on the plane. -/
theorem isClosed_compLE : IsClosed {p : Plane × Plane | CompLE p.1 p.2} := by
  have h (i : Fin 2) : IsClosed {p : Plane × Plane | p.1 i ≤ p.2 i} :=
    isClosed_le ((EuclideanSpace.proj i).continuous.comp continuous_fst)
      ((EuclideanSpace.proj i).continuous.comp continuous_snd)
  exact (h 0).inter (h 1)

/-- The planar and two-dimensional Poisson process predicates coincide. -/
theorem IsPoissonPointProcess.toHigherDim
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set Plane} {μ : Measure Plane}
    (hX : IsPoissonPointProcess P X μ) : HigherDim.IsPoissonPointProcess P X μ :=
  ⟨hX.measurable_encard_inter, hX.hasLaw_encard_inter, hX.iIndepFun_encard_inter⟩

/-- Talagrand's level bound for the longest planar chain at real intensity. -/
theorem poisson_planar_longestChain_level_bound
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set Plane} (U : Set Plane) (t : ℝ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U fun _ => t))
    (D : Set Plane) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    P.real {ω | (longestChain (X ω ∩ D)).toNat ≤ b} *
      P.real {ω | a ≤ (longestChain (X ω ∩ D)).toNat} ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  have h := HigherDim.poisson_real_intensity_chain_level_bound U t hX.toHigherDim
    D hD hb CompLE isClosed_compLE.measurableSet a b ha hab
  simpa only [longestChain_eq_chainHeight] using h

end ParetoPeeling
