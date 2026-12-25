import ParetoPeeling.Steps.Sec3.HammersleyPoissonCloud
import ParetoPeeling.Steps.Sec3.PoissonRealIntensityIntegrability

/-! # Poisson particle counts

The finite-cutoff particle count is an almost everywhere measurable and
integrable random variable for a unit-intensity Poisson cloud.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling

/-- The empty particle configuration is finite to the left of every cutoff. -/
theorem hammersleyLeftFinite_empty : HammersleyLeftFinite (∅ : Set ℝ) := by
  intro r
  simp

/-- Particle count for a planar update cloud on a finite rectangle. -/
noncomputable def hammersleyPoissonCount (Z : Set Plane) (T r : ℝ) : ℕ := by
  classical
  let E := hammersleyPoissonUpdates Z T
  exact if h : HammersleyUpdatesLeftFinite E ∧
      (∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) then
    (hammersleyCloudTruncated ∅ hammersleyLeftFinite_empty E h.1 h.2 r).card
  else 0

/-- The particle count equals the longest-chain length almost surely. -/
theorem poisson_hammersleyCount_eq_longestChain_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Set Plane)
    (hZ : IsPoissonPointProcess P Z volume) (T r : ℝ) :
    ∀ᵐ ω ∂P, hammersleyPoissonCount (Z ω) T r =
      (longestChain (Z ω ∩ rect 0 (pt T r))).toNat := by
  filter_upwards [poisson_longestChain_eq_hammersleyCloudTruncated
    P Z hZ T hammersleyLeftFinite_empty] with ω hω
  obtain ⟨hE, hties, heq⟩ := hω
  have hregular : HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates (Z ω) T) ∧
      (∀ p ∈ hammersleyPoissonUpdates (Z ω) T,
        ∀ q ∈ hammersleyPoissonUpdates (Z ω) T, p.1 = q.1 → p = q) := ⟨hE, hties⟩
  unfold hammersleyPoissonCount
  dsimp only
  rw [dif_pos hregular]
  have h := congrArg ENat.toNat (heq r).symm
  simpa using h

/-- The Poisson particle count is almost everywhere measurable and has a
finite mean. -/
theorem poisson_hammersleyCount_integrable
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Set Plane)
    (hZ : IsPoissonPointProcess P Z volume) (T r : ℝ) :
    AEMeasurable (fun ω => hammersleyPoissonCount (Z ω) T r) P ∧
      Integrable (fun ω => (hammersleyPoissonCount (Z ω) T r : ℝ)) P := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hZ' : HigherDim.IsPoissonPointProcess P Z
      (((volume : Measure Plane).restrict Set.univ).withDensity (fun _ => ENNReal.ofReal (1 : ℝ))) := by
    simpa only [Measure.restrict_univ, withDensity_const, ENNReal.ofReal_one, one_smul] using hZ.toHigherDim
  have h := HigherDim.poisson_real_intensity_chainHeight_integrable Set.univ 1 hZ'
    (rect 0 (pt T r)) (isClosed_rect _ _).measurableSet (isCompact_rect _ _).isBounded
    CompLE isClosed_compLE.measurableSet
  have heq := poisson_hammersleyCount_eq_longestChain_ae P Z hZ T r
  constructor
  · apply h.1.congr
    filter_upwards [heq] with ω hω
    simpa only [longestChain_eq_chainHeight] using hω.symm
  · apply h.2.congr
    filter_upwards [heq] with ω hω
    simpa only [longestChain_eq_chainHeight] using congrArg (fun n : ℕ => (n : ℝ)) hω.symm

end ParetoPeeling
