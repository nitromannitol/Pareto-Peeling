import ParetoPeeling.Steps.Thm81.PoissonMapping
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scaling real-intensity Poisson clouds

A positive scaling of a homogeneous cloud converts its intensity to one
when the scaling factor has the appropriate power.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Scaling a homogeneous Poisson cloud of positive real intensity `t` by
`c` gives unit intensity when `c ^ d = t`. -/
theorem poisson_scale_real_to_unit {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space d)} {t : ℝ} (ht : 0 < t)
    (hX : IsPoissonPointProcess P X
      (((volume : Measure (Space d)).restrict Set.univ).withDensity (fun _ => ENNReal.ofReal t)))
    (c : ℝ) (hc : 0 < c) (hcd : c ^ d = t) :
    IsPoissonPointProcess P (fun ω => (fun x : Space d => c • x) '' X ω) volume := by
  let e : Space d ≃ᵐ Space d := (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  have he : (e : Space d → Space d) = fun x => c • x := rfl
  have hp := poisson_map_measurableEquiv hX e
  have hmap : (((volume : Measure (Space d)).restrict Set.univ).withDensity
      (fun _ => ENNReal.ofReal t)).map e = volume := by
    rw [Measure.restrict_univ, withDensity_const, Measure.map_smul]
    have h2 : Measure.map e (volume : Measure (Space d)) =
        ENNReal.ofReal |(c ^ Module.finrank ℝ (Space d))⁻¹| • volume := by
      rw [he]
      exact Measure.map_addHaar_smul volume hc.ne'
    rw [h2, finrank_euclideanSpace_fin, hcd, smul_smul, ← ENNReal.ofReal_mul ht.le,
      abs_of_nonneg (inv_nonneg.2 ht.le), mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one,
      one_smul]
  rw [hmap] at hp
  rw [← he]
  exact hp

/-- Scaling a planar cloud of intensity `t` by `sqrt t` gives unit intensity. -/
theorem poisson_scale_sqrt_to_unit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Set (Space 2)} {t : ℝ} (ht : 0 < t)
    (hX : IsPoissonPointProcess P X
      (((volume : Measure (Space 2)).restrict Set.univ).withDensity (fun _ => ENNReal.ofReal t))) :
    IsPoissonPointProcess P (fun ω => (fun x : Space 2 => Real.sqrt t • x) '' X ω) volume :=
  poisson_scale_real_to_unit ht hX (Real.sqrt t) (Real.sqrt_pos.2 ht) (Real.sq_sqrt ht.le)

end ParetoPeeling.HigherDim
