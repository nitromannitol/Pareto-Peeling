import ParetoPeeling.Steps.Thm81.PoissonCompactConcentration
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Poisson concentration for the intensity used in the scaling limit. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Talagrand concentration for chains in a bounded measurable set under the
Poisson intensity of the scaling limit. -/
theorem poisson_intensity_chain_level_bound
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (U : Set (Space d)) (n : ℕ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ b} *
      P.real {ω | a ≤ ((X ω ∩ D).chainHeight r).toNat} ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  letI : IsLocallyFiniteMeasure (poissonIntensity U n) :=
    IsLocallyFiniteMeasure.withDensity_ofReal continuous_const
  letI : Measure.InnerRegularCompactLTTop (poissonIntensity U n) := by
    unfold poissonIntensity
    rw [withDensity_const]
    infer_instance
  letI : NullSingletonClass (poissonIntensity U n) := by
    unfold poissonIntensity
    infer_instance
  have hcompact : IsCompact (closure D) := hb.isCompact_closure
  have hfin : poissonIntensity U n D < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top
  exact poisson_chain_level_bound_of_compact_cover hTal hX D (closure D) hD hfin
    hcompact subset_closure r hr a b ha hab

/-- The lower tail bound at an integer median follows from the upper median
inequality and the Poisson chain concentration estimate. -/
theorem poisson_intensity_chain_lower_tail_of_median
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (U : Set (Space d)) (n : ℕ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (m b : ℕ) (hm : 0 < m) (hbm : b ≤ m)
    (hmedian : 1 / 2 ≤ P.real {ω | m ≤ ((X ω ∩ D).chainHeight r).toNat}) :
    P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ b} ≤
      2 * Real.exp (-(((m : ℝ) - b)^2) / (4 * m)) := by
  have h := poisson_intensity_chain_level_bound hTal U n hX D hD hb r hr m b hm hbm
  have hp : 0 ≤ P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ b} := measureReal_nonneg
  nlinarith

/-- The upper tail bound at an integer median follows from the lower median
inequality and the Poisson chain concentration estimate. -/
theorem poisson_intensity_chain_upper_tail_of_median
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (U : Set (Space d)) (n : ℕ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (a m : ℕ) (ha : 0 < a) (hma : m ≤ a)
    (hmedian : 1 / 2 ≤ P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ m}) :
    P.real {ω | a ≤ ((X ω ∩ D).chainHeight r).toNat} ≤
      2 * Real.exp (-(((a : ℝ) - m)^2) / (4 * a)) := by
  have h := poisson_intensity_chain_level_bound hTal U n hX D hD hb r hr a m ha hma
  have hp : 0 ≤ P.real {ω | a ≤ ((X ω ∩ D).chainHeight r).toNat} := measureReal_nonneg
  nlinarith

end ParetoPeeling.HigherDim
