import ParetoPeeling.Steps.Corrected.GeneralCorollariesTransport
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Change of variables for positive mass primitives -/

open Set MeasureTheory

namespace ParetoPeeling

/-- The derivative of a positive mass primitive is its density. -/
theorem massPrimitive_hasDerivAt {α : ℝ → ℝ} (hα : Continuous α) (x : ℝ) :
    HasDerivAt (fun t => intervalIntegral α 0 t volume) (α x) x :=
  intervalIntegral.integral_hasDerivAt_right (hα.intervalIntegrable 0 x)
    hα.aestronglyMeasurable.stronglyMeasurableAtFilter hα.continuousAt

/-- A surjective mass primitive pushes its density-weighted Lebesgue measure
to Lebesgue measure. -/
theorem massPrimitive_map_withDensity {α : ℝ → ℝ} (hα : Continuous α)
    (hpos : ∀ t, 0 < α t)
    (hsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume)) :
    Measure.map (fun t => intervalIntegral α 0 t volume)
      (volume.withDensity fun t => ENNReal.ofReal (α t)) = volume := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure ℝ))
    (f := fun t => intervalIntegral α 0 t volume)
    (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (α t))
    (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (massPrimitive_hasDerivAt hα x).hasFDerivAt.hasFDerivWithinAt)
    (massPrimitive_strictMono hα hpos).injective.injOn
  simpa only [Measure.restrict_univ, Set.image_univ, hsurj.range_eq,
    ContinuousLinearMap.det_toSpanSingleton, abs_of_pos (hpos _)] using h

/-- The product of two mass primitives sends the product density to planar
Lebesgue measure, expressed on the Cartesian product. -/
theorem massPrimitives_map_withDensity {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume)) :
    Measure.map (fun z : ℝ × ℝ =>
      (intervalIntegral α 0 z.1 volume, intervalIntegral β 0 z.2 volume))
      (volume.withDensity fun z : ℝ × ℝ => ENNReal.ofReal (α z.1 * β z.2)) = volume := by
  let μα : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (α t)
  let μβ : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (β t)
  have hprod : μα.prod μβ =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun z => ENNReal.ofReal (α z.1 * β z.2)) := by
    rw [Measure.volume_eq_prod, prod_withDensity
      (hα.measurable.ennreal_ofReal) (hβ.measurable.ennreal_ofReal)]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (le_of_lt (hαpos z.1))).symm
  rw [← hprod]
  change Measure.map (Prod.map (fun t => intervalIntegral α 0 t volume)
    (fun t => intervalIntegral β 0 t volume)) (μα.prod μβ) = volume
  rw [← Measure.map_prod_map μα μβ
    ((intervalIntegral.differentiable_integral_of_continuous (a := 0) hα).continuous.measurable)
    ((intervalIntegral.differentiable_integral_of_continuous (a := 0) hβ).continuous.measurable)]
  rw [massPrimitive_map_withDensity hα hαpos hαsurj,
    massPrimitive_map_withDensity hβ hβpos hβsurj, ← Measure.volume_eq_prod]

end ParetoPeeling
