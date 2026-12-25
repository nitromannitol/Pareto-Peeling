import ParetoPeeling.Steps.Thm81.PoissonCompactConcentration
import ParetoPeeling.Steps.Thm81.TalagrandReindex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Concentration at real Poisson intensities

Talagrand's convex-distance inequality bounds chain-height level events
for bounded measurable sets at arbitrary nonnegative real intensity.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The product of the lower and upper chain-height level probabilities is
bounded at arbitrary real intensity. -/
theorem poisson_real_intensity_chain_level_bound
    {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (U : Set (Space d)) (t : ℝ)
    (hX : IsPoissonPointProcess P X (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (a b : ℕ) (ha : 0 < a) (hab : b ≤ a) :
    P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ b} *
      P.real {ω | a ≤ ((X ω ∩ D).chainHeight r).toNat} ≤
      Real.exp (-(((a : ℝ) - b)^2) / (4 * a)) := by
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  letI : IsLocallyFiniteMeasure (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal continuous_const
  letI : Measure.InnerRegularCompactLTTop (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)) := by
    rw [withDensity_const]
    infer_instance
  letI : NullSingletonClass (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)) := by
    infer_instance
  have hcompact : IsCompact (closure D) := hb.isCompact_closure
  have hfin : ((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t) D < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hcompact.measure_lt_top
  exact poisson_chain_level_bound_of_compact_cover talagrandProductConcentrationInput_holds
    hX D (closure D) hD hfin hcompact subset_closure r hr a b ha hab

/-- A median bounds the lower tail of a chain height at real intensity. -/
theorem poisson_real_intensity_chain_lower_tail_of_median
    {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (U : Set (Space d)) (t : ℝ)
    (hX : IsPoissonPointProcess P X
      (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (m b : ℕ) (hm : 0 < m) (hbm : b ≤ m)
    (hmedian : 1 / 2 ≤ P.real {ω | m ≤ ((X ω ∩ D).chainHeight r).toNat}) :
    P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ b} ≤
      2 * Real.exp (-(((m : ℝ) - b)^2) / (4 * m)) := by
  have h := poisson_real_intensity_chain_level_bound U t hX D hD hb r hr m b hm hbm
  have hp : 0 ≤ P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ b} := measureReal_nonneg
  nlinarith

/-- A median bounds the upper tail of a chain height at real intensity. -/
theorem poisson_real_intensity_chain_upper_tail_of_median
    {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (U : Set (Space d)) (t : ℝ)
    (hX : IsPoissonPointProcess P X
      (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (a m : ℕ) (ha : 0 < a) (hma : m ≤ a)
    (hmedian : 1 / 2 ≤ P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ m}) :
    P.real {ω | a ≤ ((X ω ∩ D).chainHeight r).toNat} ≤
      2 * Real.exp (-(((a : ℝ) - m)^2) / (4 * a)) := by
  have h := poisson_real_intensity_chain_level_bound U t hX D hD hb r hr a m ha hma
  have hp : 0 ≤ P.real {ω | a ≤ ((X ω ∩ D).chainHeight r).toNat} := measureReal_nonneg
  nlinarith

end ParetoPeeling.HigherDim
