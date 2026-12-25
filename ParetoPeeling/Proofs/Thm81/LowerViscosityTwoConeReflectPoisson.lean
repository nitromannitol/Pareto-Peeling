import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeReflect
import ParetoPeeling.Steps.Thm81.PoissonMapping

/-! # The reflected Poisson cloud (two-active-cone case)

The coordinate reflection is a linear isometry, so it preserves Lebesgue measure. The image of a
Poisson cloud of intensity `poissonIntensity U n` under the reflection is a Poisson cloud of
intensity `poissonIntensity (reflectLin j '' U) n`. The reflected open bounded set is open, bounded
and Pareto efficient when `U` is. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The coordinate reflection as a linear isometry equivalence. -/
noncomputable def reflectIso {d : ℕ} (j : Fin d) : Space d ≃ₗᵢ[ℝ] Space d :=
  { reflectEquiv j with norm_map' := fun v => norm_reflectLin j v }

theorem reflectIso_apply {d : ℕ} (j : Fin d) (v : Space d) :
    reflectIso j v = reflectLin j v := rfl

theorem measurePreserving_reflectLin {d : ℕ} (j : Fin d) :
    MeasurePreserving (reflectLin j) volume volume :=
  (reflectIso j).measurePreserving

theorem poissonIntensity_map_reflectLin {d : ℕ} (j : Fin d) (U : Set (Space d))
    (hU : IsOpen U) (n : ℕ) :
    (poissonIntensity U n).map (reflectLin j) = poissonIntensity (reflectLin j '' U) n := by
  have hmeas : Measurable (reflectLin j) :=
    (LinearMap.toContinuousLinearMap (reflectLin j)).continuous.measurable
  have hinj : Function.Injective (reflectLin j) := by
    intro u v huv
    have := congrArg (reflectLin j) huv
    simp only [reflectLin_reflectLin] at this
    exact this
  have hmp := measurePreserving_reflectLin j
  have hUm : MeasurableSet U := hU.measurableSet
  have heU : MeasurableSet (reflectLin j '' U) := by
    have hopen : IsOpen (reflectLin j '' U) :=
      ((reflectEquiv j).toContinuousLinearEquiv.toHomeomorph).isOpenMap U hU
    exact hopen.measurableSet
  ext B hB
  rw [Measure.map_apply hmeas hB]
  unfold poissonIntensity
  rw [withDensity_apply _ (hmeas hB), withDensity_apply _ hB, setLIntegral_const,
    setLIntegral_const, Measure.restrict_apply (hmeas hB), Measure.restrict_apply hB]
  congr 1
  have hset : reflectLin j ⁻¹' (B ∩ reflectLin j '' U) = reflectLin j ⁻¹' B ∩ U := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_image]
    constructor
    · rintro ⟨hB', u, hu, hux⟩
      have : u = x := hinj hux
      exact ⟨hB', this ▸ hu⟩
    · rintro ⟨hB', hx⟩
      exact ⟨hB', x, hx, rfl⟩
  rw [← hset]
  exact hmp.measure_preimage (hB.inter heU).nullMeasurableSet

theorem isPoissonPointProcess_reflectLin_image {d : ℕ} (j : Fin d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {U : Set (Space d)} (hU : IsOpen U) {n : ℕ}
    (hX : IsPoissonPointProcess P X (poissonIntensity U n)) :
    IsPoissonPointProcess P (fun ω => reflectLin j '' X ω)
      (poissonIntensity (reflectLin j '' U) n) := by
  let e : Space d ≃ᵐ Space d := ((reflectEquiv j).toContinuousLinearEquiv.toHomeomorph).toMeasurableEquiv
  have h := poisson_map_measurableEquiv hX e
  have hmap : (poissonIntensity U n).map e = poissonIntensity (reflectLin j '' U) n := by
    have := poissonIntensity_map_reflectLin j U hU n
    exact this
  rw [hmap] at h
  exact h

theorem isOpen_reflectLin_image {d : ℕ} (j : Fin d) {U : Set (Space d)} (hU : IsOpen U) :
    IsOpen (reflectLin j '' U) :=
  ((reflectEquiv j).toContinuousLinearEquiv.toHomeomorph).isOpenMap U hU

theorem isBounded_reflectLin_image {d : ℕ} (j : Fin d) {U : Set (Space d)}
    (hbd : Bornology.IsBounded U) : Bornology.IsBounded (reflectLin j '' U) :=
  (LinearMap.toContinuousLinearMap (reflectLin j)).lipschitz.isBounded_image hbd

theorem isParetoEfficient_reflectLin_image {d : ℕ} (j : Fin d) {U : Set (Space d)}
    (hU : IsParetoEfficient linfNorm U) : IsParetoEfficient linfNorm (reflectLin j '' U) := by
  have hcl : closure (reflectLin j '' U) = reflectLin j '' closure U :=
    ((reflectEquiv j).toContinuousLinearEquiv.toHomeomorph.image_closure U).symm
  unfold IsParetoEfficient at hU ⊢
  rw [hcl, paretoHull_reflectLin, interior_reflectLin_image, hU]

end ParetoPeeling.HigherDim
