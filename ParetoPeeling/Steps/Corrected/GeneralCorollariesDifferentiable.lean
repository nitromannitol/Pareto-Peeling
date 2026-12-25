import ParetoPeeling.Steps.Corrected.GeneralCorollariesJacobian
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Differentiability of mass-coordinate homeomorphisms -/

open MeasureTheory
namespace ParetoPeeling

/-- The inverse mass coordinate has the reciprocal density as its derivative. -/
theorem massPrimitiveHomeomorph_symm_hasDerivAt (α : ℝ → ℝ)
    (hα : Continuous α) (hpos : ∀ t, 0 < α t)
    (hsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume)) (y : ℝ) :
    HasDerivAt (massPrimitiveHomeomorph α hα hpos hsurj).symm
      (α ((massPrimitiveHomeomorph α hα hpos hsurj).symm y))⁻¹ y := by
  let A := massPrimitiveHomeomorph α hα hpos hsurj
  apply HasDerivAt.of_local_left_inverse A.symm.continuous.continuousAt
    (massPrimitive_hasDerivAt hα (A.symm y)) (ne_of_gt (hpos _))
  exact Filter.Eventually.of_forall fun z => A.apply_symm_apply z

/-- A mass coordinate is continuously differentiable. -/
theorem massPrimitive_contDiff (α : ℝ → ℝ) (hα : Continuous α) :
    ContDiff ℝ 1 (fun t => intervalIntegral α 0 t volume) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (massPrimitive_hasDerivAt hα x).differentiableAt, ?_⟩
  have heq : deriv (fun t => intervalIntegral α 0 t volume) = α := by
    funext x
    exact (massPrimitive_hasDerivAt hα x).deriv
  rw [heq]
  exact hα

/-- The inverse mass coordinate is continuously differentiable. -/
theorem massPrimitiveHomeomorph_symm_contDiff (α : ℝ → ℝ)
    (hα : Continuous α) (hpos : ∀ t, 0 < α t)
    (hsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume)) :
    ContDiff ℝ 1 (massPrimitiveHomeomorph α hα hpos hsurj).symm := by
  let A := massPrimitiveHomeomorph α hα hpos hsurj
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (massPrimitiveHomeomorph_symm_hasDerivAt α hα hpos hsurj x).differentiableAt, ?_⟩
  have heq : deriv A.symm = fun x => (α (A.symm x))⁻¹ := by
    funext x
    exact (massPrimitiveHomeomorph_symm_hasDerivAt α hα hpos hsurj x).deriv
  change Continuous (deriv A.symm)
  rw [heq]
  exact (hα.comp A.symm.continuous).inv₀ (fun x => ne_of_gt (hpos _))

/-- Coordinatewise continuously differentiable maps are continuously differentiable
on the Euclidean plane. -/
theorem coordinateMap_contDiff {A B : ℝ → ℝ} (hA : ContDiff ℝ 1 A)
    (hB : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 (fun x : Plane => pt (A (x 0)) (B (x 1))) := by
  apply contDiff_piLp'
  intro i
  fin_cases i
  · simpa [Function.comp_def] using hA.comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2)))
  · simpa [Function.comp_def] using hB.comp (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2)))

/-- Both directions of the mass-coordinate homeomorphism are continuously differentiable. -/
theorem massCoordinates_contDiff (α β : ℝ → ℝ)
    (hα : Continuous α) (hβ : Continuous β)
    (hαpos : ∀ t, 0 < α t) (hβpos : ∀ t, 0 < β t)
    (hαsurj : Function.Surjective (fun t => intervalIntegral α 0 t volume))
    (hβsurj : Function.Surjective (fun t => intervalIntegral β 0 t volume)) :
    let T := coordinateHomeomorph (massPrimitiveHomeomorph α hα hαpos hαsurj)
      (massPrimitiveHomeomorph β hβ hβpos hβsurj)
    ContDiff ℝ 1 T ∧ ContDiff ℝ 1 T.symm := by
  exact ⟨coordinateMap_contDiff (massPrimitive_contDiff α hα) (massPrimitive_contDiff β hβ),
    coordinateMap_contDiff (massPrimitiveHomeomorph_symm_contDiff α hα hαpos hαsurj)
      (massPrimitiveHomeomorph_symm_contDiff β hβ hβpos hβsurj)⟩

end ParetoPeeling
