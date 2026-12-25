import ParetoPeeling.Steps.Thm81.PoissonChainAEMeasurable
import ParetoPeeling.Steps.Thm81.Integrability

/-! Integrability of Poisson chain heights. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A Poisson chain height with an almost everywhere measurable realization is
integrable on every measurable region of finite intensity. -/
theorem poisson_integrable_chainHeight {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (D : Set (Space d))
    (hD : MeasurableSet D) (hfin : μ D < ∞) (r : Space d → Space d → Prop)
    (hmeas : AEMeasurable (fun ω => ((X ω ∩ D).chainHeight r).toNat) P) :
    Integrable (fun ω => (((X ω ∩ D).chainHeight r).toNat : ℝ)) P := by
  apply (poisson_integrable_count hX hD hfin).mono_nonneg
    ((Measurable.of_discrete : Measurable (fun n : ℕ => (n : ℝ))).comp_aemeasurable
      hmeas).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _
  · filter_upwards [poisson_ae_finite_inter hX hD hfin] with ω hfinite
    have hle := Set.chainHeight_le_encard (X ω ∩ D) r
    have htop : (X ω ∩ D).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr hfinite
    change (((X ω ∩ D).chainHeight r).toNat : ℝ) ≤ ((X ω ∩ D).encard.toNat : ℝ)
    exact_mod_cast ENat.toNat_le_toNat hle htop

/-- Chain height for the scaling-limit intensity is integrable on bounded
measurable regions for any measurable relation. -/
theorem poisson_intensity_chainHeight_integrable
    {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space d)} (U : Set (Space d)) (n : ℕ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U n)) (D : Set (Space d))
    (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2}) :
    Integrable (fun ω => (((X ω ∩ D).chainHeight r).toNat : ℝ)) P := by
  letI : IsLocallyFiniteMeasure (poissonIntensity U n) :=
    IsLocallyFiniteMeasure.withDensity_ofReal continuous_const
  have hfin : poissonIntensity U n D < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hb.isCompact_closure.measure_lt_top
  exact poisson_integrable_chainHeight hX D hD hfin r
    (poisson_intensity_chainHeight_aemeasurable U n hX D hD hb r hr)

end ParetoPeeling.HigherDim
