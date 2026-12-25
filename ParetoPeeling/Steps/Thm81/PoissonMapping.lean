import ParetoPeeling.Steps.Thm81.OrthantLinear
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Mapping the count-based Poisson specification through linear coordinates. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A measurable equivalence maps a Poisson cloud to a Poisson cloud with
pushforward intensity. -/
theorem poisson_map_measurableEquiv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (e : Space d ≃ᵐ Space d) :
    IsPoissonPointProcess P (fun ω => e '' X ω) (μ.map e) := by
  have hvol (B : Set (Space d)) (hB : MeasurableSet B) :
      μ (e ⁻¹' B) = μ.map e B := (Measure.map_apply e.measurable hB).symm
  have hcount (B : Set (Space d)) (ω : Ω) :
      (e '' X ω ∩ B).encard = (X ω ∩ e ⁻¹' B).encard := by
    rw [← Set.image_inter_preimage, e.injective.encard_image]
  constructor
  · intro B hB hfin
    simpa only [hcount] using hX.measurable_encard_inter (e ⁻¹' B) (hB.preimage e.measurable)
      (by rwa [hvol B hB])
  · intro B hB hfin
    simpa only [hcount, hvol B hB] using hX.hasLaw_encard_inter (e ⁻¹' B)
      (hB.preimage e.measurable) (by rwa [hvol B hB])
  · intro k B hB hfin hdisj
    simpa only [hcount] using hX.iIndepFun_encard_inter k (fun i => e ⁻¹' B i)
      (fun i => (hB i).preimage e.measurable)
      (fun i => by rw [hvol (B i) (hB i)]; exact hfin i)
      (fun i j hij => (hdisj hij).preimage e)

/-- Linear coordinates carry a unit-intensity Poisson cloud to a homogeneous
Poisson cloud, with the usual inverse-determinant intensity. -/
theorem poisson_map_linearEquiv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X (volume : Measure (Space d)))
    (A : Space d ≃ₗ[ℝ] Space d) :
    IsPoissonPointProcess P (fun ω => A '' X ω)
      (ENNReal.ofReal |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹| • volume) := by
  let e : Space d ≃ᵐ Space d := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet : LinearMap.det (A : Space d →ₗ[ℝ] Space d) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hmap : Measure.map e (volume : Measure (Space d)) =
      ENNReal.ofReal |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hp := poisson_map_measurableEquiv hX e
  rw [hmap] at hp
  simpa only [e, LinearEquiv.coe_toContinuousLinearEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
    ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.toMeasurableEquiv_coe] using hp

end ParetoPeeling.HigherDim
