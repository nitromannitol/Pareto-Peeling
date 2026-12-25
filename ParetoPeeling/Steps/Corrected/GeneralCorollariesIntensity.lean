import ParetoPeeling.Steps.Corrected.GeneralCorollariesPlane
import ParetoPeeling.Steps.Corrected.GeneralCorollariesPoisson

/-! # Poisson intensity under mass coordinates -/

open Set MeasureTheory
open scoped ENNReal

namespace ParetoPeeling

/-- A scaled product-density intensity becomes a constant intensity under
the coordinate primitives. -/
theorem massCoordinates_map_poissonIntensity {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume))
    (D : Set Plane) (hD : MeasurableSet D) (k : ℝ) (hk : 0 ≤ k) :
    let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
      (intervalIntegral β 0 (x 1) volume)
    (poissonIntensity (T ⁻¹' D) fun x => k * (α (x 0) * β (x 1))).map T =
      poissonIntensity D (fun _ => k) := by
  let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj)
  let g : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (α (x 0) * β (x 1))
  have hg : Measurable g := by
    exact ((hα.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable).mul
      (hβ.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable)).ennreal_ofReal
  change (poissonIntensity (T ⁻¹' D) fun x => k * (α (x 0) * β (x 1))).map T = _
  have hT := T.continuous.measurable
  have hdensity : (fun x : Plane => ENNReal.ofReal (k * (α (x 0) * β (x 1)))) =
      ENNReal.ofReal k • g := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hk, g]
  have hmap : Measure.map T (volume.withDensity g) = volume :=
    massCoordinates_map_withDensity hα hβ hαpos hβpos hαsurj hβsurj
  rw [poissonIntensity, ← restrict_withDensity (hT hD), hdensity,
    withDensity_smul _ hg, Measure.restrict_smul,
    Measure.map_smul, ← Measure.restrict_map hT hD,
    hmap]
  simp [poissonIntensity]

/-- A product-density Poisson cloud becomes a constant-density cloud under
mass coordinates. -/
theorem IsPoissonPointProcess.massCoordinates_image
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set Plane}
    {α β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume))
    (D : Set Plane) (hD : MeasurableSet D) (k : ℝ) (hk : 0 ≤ k) :
    let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
      (intervalIntegral β 0 (x 1) volume)
    IsPoissonPointProcess P X
      (poissonIntensity (T ⁻¹' D) fun x => k * (α (x 0) * β (x 1))) →
    IsPoissonPointProcess P (fun ω => T '' X ω) (poissonIntensity D fun _ => k) := by
  let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
    (massPrimitiveHomeomorph β hβ hβpos hβsurj)
  change IsPoissonPointProcess P X
      (poissonIntensity (T ⁻¹' D) fun x => k * (α (x 0) * β (x 1))) →
    IsPoissonPointProcess P (fun ω => T '' X ω) (poissonIntensity D fun _ => k)
  intro hX
  have h := hX.image_of_injective T.continuous.measurable T.injective
  have hm : (poissonIntensity (T ⁻¹' D) fun x => k * (α (x 0) * β (x 1))).map T =
      poissonIntensity D (fun _ => k) :=
    massCoordinates_map_poissonIntensity hα hβ hαpos hβpos hαsurj hβsurj D hD k hk
  rw [hm] at h
  exact h

end ParetoPeeling
