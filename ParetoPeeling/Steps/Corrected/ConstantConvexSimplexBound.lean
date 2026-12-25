import ParetoPeeling.Steps.Corrected.ConstantConvexDensity
import ParetoPeeling.Proofs.Sec3.NDSConsistency

/-! # Simplex chain bounds for constant density -/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise

namespace ParetoPeeling

universe u

/-- For a constant density, on one event every flat-cone coordinate process
satisfies every simplex upper bound with the exact Jacobian-density constant.
The event is independent of the simplex vertex and slope. -/
theorem ae_constant_flatCone_simplex_bound (hI : LongestChainBoxInput)
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (hU : IsOpen U)
    (hf : IsAdmissibleDensity U f) (c : ℝ) (hc : 0 < c)
    (hconst : ∀ x ∈ U, f x = c) (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∀ p ∈ φ.cornerSet, ∀ v : Plane, 0 < v 0 → 0 < v 1 → ∀ x : Plane,
      limsup (fun n : ℕ =>
        (longestChain ((x +ᵥ ndsSimplex v) ∩
          (qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω)) : ℝ≥0∞) /
            (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
        (ENNReal.ofReal (cross (φ.flatW p) (φ.flatV p) * c) /
          ENNReal.ofReal (v 0 * v 1)) ^ (1 / 2 : ℝ) := by
  choose! g hg0 hgupper hgloc hgmap using fun p (hp : p ∈ φ.cornerSet) =>
    exists_flatCone_const_image_density hp hU hf hc hconst
  have hY : ∀ p ∈ φ.cornerSet, ∀ n : ℕ, IsPoissonPointProcess P
      (fun ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω)
      (poissonIntensity Set.univ fun z => (n : ℝ) * g p z) := fun p hp n => by
    rw [← hgmap p hp n]
    exact (hX n).image (lemma42LinearBijectionStep_holds φ p hp).1
      (lemma42LinearBijectionStep_holds φ p hp).2
  have h32 := (ae_ball_iff φ.countable_cornerSet).2 fun p hp =>
    prop32 hI (g p) (hg0 p hp) (hgloc p hp) Ω P
      (fun n ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω) (hY p hp)
  filter_upwards [h32] with ω hω
  intro p hp v hv0 hv1 x
  refine (hω p hp v hv0 hv1 x).trans ?_
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply ENNReal.div_le_div_right _ _
  exact iSup₂_le fun z _ => ENNReal.ofReal_le_ofReal (hgupper p hp z)

end ParetoPeeling
