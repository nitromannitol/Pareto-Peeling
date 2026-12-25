import ParetoPeeling.Steps.Corrected.GeneralCorollariesJacobian

/-! # Product coordinates on the Euclidean plane -/

open Set MeasureTheory
open scoped ENNReal

namespace ParetoPeeling

/-- The coordinate equivalence from the Euclidean plane to a pair of reals. -/
noncomputable def planePairEquiv : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

/-- The coordinate equivalence preserves planar Lebesgue measure. -/
theorem planePairEquiv_volumePreserving : MeasurePreserving planePairEquiv :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- A volume-preserving map transports a pulled-back density to that density. -/
theorem measurePreserving_map_withDensity {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure A} {ν : Measure B} {e : A → B}
    (he : MeasurePreserving e μ ν) {g : B → ℝ≥0∞} (hg : Measurable g) :
    Measure.map e (μ.withDensity (g ∘ e)) = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs, ← he.map_eq, Measure.restrict_map he.measurable hs,
    lintegral_map hg he.measurable]
  rfl

/-- Mass coordinates push the product-density measure on the Euclidean
plane to Lebesgue measure. -/
theorem massCoordinates_map_withDensity {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume)) :
    Measure.map (fun x : Plane => pt (intervalIntegral α 0 (x 0) volume)
      (intervalIntegral β 0 (x 1) volume))
      (volume.withDensity fun x : Plane => ENNReal.ofReal (α (x 0) * β (x 1))) = volume := by
  let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj)
  let G : ℝ × ℝ → ℝ × ℝ := fun z =>
    (intervalIntegral α 0 z.1 volume, intervalIntegral β 0 z.2 volume)
  let g : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (α z.1 * β z.2)
  have hg : Measurable g := (hα.measurable.comp measurable_fst |>.mul
    (hβ.measurable.comp measurable_snd)).ennreal_ofReal
  have hweighted := measurePreserving_map_withDensity planePairEquiv_volumePreserving hg
  have hcomm : (planePairEquiv : Plane → ℝ × ℝ) ∘ T = G ∘ planePairEquiv := by
    funext x
    rfl
  change Measure.map T (volume.withDensity (g ∘ planePairEquiv)) = volume
  apply planePairEquiv.measurableEmbedding.map_injective
  rw [Measure.map_map planePairEquiv.measurable T.continuous.measurable, hcomm,
    ← Measure.map_map (by fun_prop : Measurable G) planePairEquiv.measurable,
    hweighted, massPrimitives_map_withDensity hα hβ hαpos hβpos hαsurj hβsurj,
    planePairEquiv_volumePreserving.map_eq]

end ParetoPeeling
