import ParetoPeeling.Proofs.Sec8.Thm81CellsIntensity
import ParetoPeeling.Proofs.Sec8.Thm81Occupancy

/-! Concentration of occupied prism cells in the thin domain. -/

open MeasureTheory
open scoped ENNReal

namespace ParetoPeeling.Thm81

/-- If the prism cells fit and have mean at least four, then the probability
    of fewer than a quarter of the levels being good is exponentially small. -/
theorem poisson3_measure_few_good_prism_levels_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {δ h ε : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    {Y : Ω → Set Space3} (n m : ℕ)
    (hY : HigherDim.IsPoissonPointProcess P Y (HigherDim.poissonIntensity (thinDomain δ) n))
    (hfit : ∀ ℓ < m, h * (2 * ((ℓ : ℝ) + 1) + ε) < 1)
    (hmean : 4 ≤ (n : ℝ) * (δ * h ^ 3 / 2) * (2 * ε) ^ 3)
    (G : Ω → Finset ℕ)
    (hG : ∀ ω, ∀ ℓ < m, (∀ c, (Y ω ∩ prismCell δ h ε ℓ c).Nonempty) → ℓ ∈ G ω) :
    P {ω | ¬ ((m : ℝ) ≤ 4 * (G ω).card)} ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) / 64))) := by
  apply poisson3_measure_few_good_levels_le hY m (prismCell δ h ε)
  · exact measurableSet_prismCell δ h ε
  · exact poissonIntensity_prismCell_lt_top_all hδ hh n
  · exact fun ℓ hℓ c => four_le_poissonIntensity_prismCell hδ hh hε n ℓ c (hfit ℓ hℓ) hmean
  · exact fun _ _ _ _ hne => prismCell_disjoint hε' hne
  · exact hG

end ParetoPeeling.Thm81
