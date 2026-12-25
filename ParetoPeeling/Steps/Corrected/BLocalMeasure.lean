import ParetoPeeling.Steps.Corrected.BLocalPrimitive

/-! # Local factors for Theorem B: pushforward of the product intensity

The extended local primitive is differentiable off the two endpoints, so the one-dimensional
change of variables pushes the weighted Lebesgue measure to Lebesgue measure; the product and
Poisson-cloud statements are the transport of `Steps/Corrected/GeneralCorollaries*`,
with the global continuity hypotheses replaced by measurability. -/

open Set MeasureTheory Filter
open scoped ENNReal

namespace ParetoPeeling

theorem ae_notMem_pair (a b : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ ({a, b} : Set ℝ)ᶜ := by
  have h : (volume : Measure ℝ) ({a, b} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have := measure_eq_zero_iff_ae_notMem.1 h
  exact this

namespace LocalFactor

variable {α : ℝ → ℝ} {a b s : ℝ} (hF : LocalFactor α a b s)
include hF

/-- The extended local primitive pushes the extended factor's weighted Lebesgue measure to
Lebesgue measure. -/
theorem map_withDensity :
    Measure.map (localPrim α a b s)
      (volume.withDensity fun t => ENNReal.ofReal (localExt α a b t)) = volume := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure ℝ))
    (f := localPrim α a b s)
    (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (localExt α a b t))
    (s := ({a, b} : Set ℝ)ᶜ) (Set.toFinite _).measurableSet.compl.nullMeasurableSet
    (fun x hx => (hF.hasDerivAt_localPrim hx).hasFDerivAt.hasFDerivWithinAt)
    (hF.localPrim_strictMono.injective.injOn)
  have himg : localPrim α a b s '' ({a, b} : Set ℝ)ᶜ =
      (localPrim α a b s '' ({a, b} : Set ℝ))ᶜ :=
    hF.homeo.image_compl _
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ localPrim α a b s '' ({a, b} : Set ℝ)ᶜ := by
    rw [himg]
    have h0 : (volume : Measure ℝ) (localPrim α a b s '' ({a, b} : Set ℝ)) = 0 :=
      ((Set.toFinite _).image _).measure_zero _
    exact measure_eq_zero_iff_ae_notMem.1 h0
  rw [Measure.restrict_eq_self_of_ae_mem (ae_notMem_pair a b),
    Measure.restrict_eq_self_of_ae_mem hnull] at h
  simpa only [ContinuousLinearMap.det_toSpanSingleton,
    abs_of_pos (hF.localExt_pos _)] using h

end LocalFactor

/-- Product of two one-dimensional pushforwards. -/
theorem prod_map_withDensity {A B α β : ℝ → ℝ} (hAc : Continuous A) (hBc : Continuous B)
    (hαm : Measurable α) (hβm : Measurable β) (hαpos : ∀ t, 0 < α t)
    (hA : Measure.map A (volume.withDensity fun t => ENNReal.ofReal (α t)) = volume)
    (hB : Measure.map B (volume.withDensity fun t => ENNReal.ofReal (β t)) = volume) :
    Measure.map (fun z : ℝ × ℝ => (A z.1, B z.2))
      (volume.withDensity fun z : ℝ × ℝ => ENNReal.ofReal (α z.1 * β z.2)) = volume := by
  let μα : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (α t)
  let μβ : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (β t)
  have hprod : μα.prod μβ =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun z => ENNReal.ofReal (α z.1 * β z.2)) := by
    rw [Measure.volume_eq_prod, prod_withDensity
      (hαm.ennreal_ofReal) (hβm.ennreal_ofReal)]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (le_of_lt (hαpos z.1))).symm
  rw [← hprod]
  change Measure.map (Prod.map A B) (μα.prod μβ) = volume
  rw [← Measure.map_prod_map μα μβ hAc.measurable hBc.measurable]
  rw [hA, hB, ← Measure.volume_eq_prod]

/-- Plane version of `prod_map_withDensity`. -/
theorem coordinateHomeomorph_map_withDensity (A B : ℝ ≃ₜ ℝ) {α β : ℝ → ℝ}
    (hαm : Measurable α) (hβm : Measurable β) (hαpos : ∀ t, 0 < α t)
    (hA : Measure.map A (volume.withDensity fun t => ENNReal.ofReal (α t)) = volume)
    (hB : Measure.map B (volume.withDensity fun t => ENNReal.ofReal (β t)) = volume) :
    Measure.map (coordinateHomeomorph A B)
      (volume.withDensity fun x : Plane => ENNReal.ofReal (α (x 0) * β (x 1))) = volume := by
  let T := coordinateHomeomorph A B
  let G : ℝ × ℝ → ℝ × ℝ := fun z => (A z.1, B z.2)
  let g : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (α z.1 * β z.2)
  have hg : Measurable g := (hαm.comp measurable_fst |>.mul
    (hβm.comp measurable_snd)).ennreal_ofReal
  have hweighted := measurePreserving_map_withDensity planePairEquiv_volumePreserving hg
  have hcomm : (planePairEquiv : Plane → ℝ × ℝ) ∘ T = G ∘ planePairEquiv := by
    funext x
    rfl
  change Measure.map T (volume.withDensity (g ∘ planePairEquiv)) = volume
  apply planePairEquiv.measurableEmbedding.map_injective
  rw [Measure.map_map planePairEquiv.measurable T.continuous.measurable, hcomm,
    ← Measure.map_map (by fun_prop : Measurable G) planePairEquiv.measurable,
    hweighted, prod_map_withDensity A.continuous B.continuous hαm hβm hαpos hA hB,
    planePairEquiv_volumePreserving.map_eq]

/-- Two local factors: the scaled product intensity becomes a constant intensity. -/
theorem localMassCoordinates_map_poissonIntensity {α β : ℝ → ℝ} {a₁ a₂ b₁ b₂ s t : ℝ}
    (hα : LocalFactor α a₁ a₂ s) (hβ : LocalFactor β b₁ b₂ t)
    (D : Set Plane) (hD : MeasurableSet D) (k : ℝ) (hk : 0 ≤ k) :
    (poissonIntensity ((coordinateHomeomorph hα.homeo hβ.homeo) ⁻¹' D)
      fun x => k * (localExt α a₁ a₂ (x 0) * localExt β b₁ b₂ (x 1))).map
        (coordinateHomeomorph hα.homeo hβ.homeo) = poissonIntensity D (fun _ => k) := by
  let T := coordinateHomeomorph hα.homeo hβ.homeo
  let g : Plane → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (localExt α a₁ a₂ (x 0) * localExt β b₁ b₂ (x 1))
  have hg : Measurable g := by
    exact ((hα.measurable_localExt.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable).mul
      (hβ.measurable_localExt.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable)).ennreal_ofReal
  have hT := T.continuous.measurable
  have hdensity : (fun x : Plane =>
      ENNReal.ofReal (k * (localExt α a₁ a₂ (x 0) * localExt β b₁ b₂ (x 1)))) =
      ENNReal.ofReal k • g := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hk, g]
  have hmap : Measure.map T (volume.withDensity g) = volume :=
    coordinateHomeomorph_map_withDensity hα.homeo hβ.homeo hα.measurable_localExt
      hβ.measurable_localExt hα.localExt_pos hα.map_withDensity hβ.map_withDensity
  rw [poissonIntensity, ← restrict_withDensity (hT hD), hdensity,
    withDensity_smul _ hg, Measure.restrict_smul,
    Measure.map_smul, ← Measure.restrict_map hT hD,
    hmap]
  simp [poissonIntensity]

/-- A product-density Poisson cloud with local factors becomes a constant-density cloud in mass
coordinates. -/
theorem IsPoissonPointProcess.localMassCoordinates_image
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set Plane}
    {α β : ℝ → ℝ} {a₁ a₂ b₁ b₂ s t : ℝ}
    (hα : LocalFactor α a₁ a₂ s) (hβ : LocalFactor β b₁ b₂ t)
    (D : Set Plane) (hD : MeasurableSet D) (k : ℝ) (hk : 0 ≤ k)
    (hX : IsPoissonPointProcess P X
      (poissonIntensity ((coordinateHomeomorph hα.homeo hβ.homeo) ⁻¹' D)
        fun x => k * (localExt α a₁ a₂ (x 0) * localExt β b₁ b₂ (x 1)))) :
    IsPoissonPointProcess P (fun ω => (coordinateHomeomorph hα.homeo hβ.homeo) '' X ω)
      (poissonIntensity D fun _ => k) := by
  have h := hX.image_of_injective
    (coordinateHomeomorph hα.homeo hβ.homeo).continuous.measurable
    (coordinateHomeomorph hα.homeo hβ.homeo).injective
  rw [localMassCoordinates_map_poissonIntensity hα hβ D hD k hk] at h
  exact h

/-- The Poisson intensity only depends on the density on the domain. -/
theorem poissonIntensity_congr {U : Set Plane} {g g' : Plane → ℝ} (hU : MeasurableSet U)
    (h : ∀ x ∈ U, g x = g' x) : poissonIntensity U g = poissonIntensity U g' := by
  unfold poissonIntensity
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [h x hx]

end ParetoPeeling
