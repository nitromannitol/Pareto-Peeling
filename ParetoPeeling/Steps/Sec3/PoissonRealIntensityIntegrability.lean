import ParetoPeeling.Steps.Sec3.PoissonRealIntensityConcentration
import ParetoPeeling.Steps.Thm81.PoissonChainIntegrability

/-! # Measurability and integrability of real-intensity chains

On bounded measurable sets, chain heights of Poisson processes at real
intensities are almost everywhere measurable and integrable.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Chain height on a bounded measurable set is almost everywhere measurable
and integrable for a Poisson process of real intensity. -/
theorem poisson_real_intensity_chainHeight_integrable
    {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (U : Set (Space d)) (t : ℝ)
    (hX : IsPoissonPointProcess P X
      (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2}) :
    AEMeasurable (fun ω => ((X ω ∩ D).chainHeight r).toNat) P ∧
      Integrable (fun ω => (((X ω ∩ D).chainHeight r).toNat : ℝ)) P := by
  let μ : Measure (Space d) :=
    ((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal t)
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  letI : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal continuous_const
  letI : Measure.InnerRegularCompactLTTop μ := by
    dsimp [μ]
    rw [withDensity_const]
    infer_instance
  letI : NullSingletonClass μ := by
    dsimp [μ]
    infer_instance
  have hfin : μ D < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hb.isCompact_closure.measure_lt_top
  have hmeas := poisson_chainHeight_aemeasurable_of_compact_cover hX D (closure D) hD hfin
    hb.isCompact_closure subset_closure r hr
  exact ⟨hmeas, poisson_integrable_chainHeight hX D hD hfin r hmeas⟩

end ParetoPeeling.HigherDim
