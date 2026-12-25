import ParetoPeeling.Steps.Sec3.HammersleyUniformPlanarLaw
import ParetoPeeling.Defs.Poisson

/-! # Poisson counts in planar strips

Coordinate rectangles have their usual planar volume. Counts in disjoint
finite-volume rectangles are independent Poisson variables.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace ParetoPeeling

/-- Planar volume on a measurable coordinate rectangle is the product of
the one-dimensional volumes. -/
theorem volume_planarCoordinateSet {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (volume : Measure Plane) (planarCoordinateSet A B) =
      (volume : Measure ℝ) A * (volume : Measure ℝ) B := by
  have hS := measurableSet_planarCoordinateSet hA hB
  have hpre : (fun q : ℝ × ℝ => pt q.1 q.2) ⁻¹' planarCoordinateSet A B = A ×ˢ B := by
    ext q
    simp [planarCoordinateSet]
  rw [← measurePreserving_planarPoint.map_eq, Measure.map_apply measurable_planarPoint hS,
    hpre, Measure.prod_prod]

/-- The natural-valued point count in a finite-intensity set has the
Poisson law with the set's intensity. -/
theorem IsPoissonPointProcess.hasLaw_natCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Set Plane} {μ : Measure Plane}
    (hZ : IsPoissonPointProcess P Z μ) {B : Set Plane} (hB : MeasurableSet B) (hfin : μ B < ∞) :
    HasLaw (fun ω => (Z ω ∩ B).encard.toNat) (poissonMeasure (μ B).toNNReal) P := by
  have hc := hZ.hasLaw_encard_inter B hB hfin
  have hm : Measurable (fun ω => (Z ω ∩ B).encard.toNat) :=
    Measurable.of_discrete.comp (hZ.measurable_encard_inter B hB hfin)
  refine ⟨hm.aemeasurable, ?_⟩
  have h := congrArg (Measure.map ENat.toNat) hc.map_eq
  rw [Measure.map_map Measurable.of_discrete (hZ.measurable_encard_inter B hB hfin),
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  simp only [Function.comp_def, ENat.toNat_coe] at h
  change _ = (poissonMeasure (μ B).toNNReal).map id at h
  rwa [Measure.map_id] at h

/-- Counts in pairwise disjoint finite-intensity sets are independent. -/
theorem IsPoissonPointProcess.iIndepFun_natCount {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Set Plane} {μ : Measure Plane}
    (hZ : IsPoissonPointProcess P Z μ) (k : ℕ) (B : Fin k → Set Plane)
    (hB : ∀ i, MeasurableSet (B i)) (hfin : ∀ i, μ (B i) < ∞)
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => (Z ω ∩ B i).encard.toNat) P := by
  exact (hZ.iIndepFun_encard_inter k B hB hfin hdisj).comp
    (fun _ => ENat.toNat) (fun _ => Measurable.of_discrete)

/-- The mean intensity of a half-open planar rectangle. -/
theorem volume_planarCoordinateSet_Ioc (a b c d : ℝ) :
    (volume : Measure Plane) (planarCoordinateSet (Ioc a b) (Ioc c d)) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [volume_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc]

/-- The point count in a half-open coordinate rectangle of a unit-intensity
planar Poisson process has mean equal to its area. -/
theorem IsPoissonPointProcess.hasLaw_natCount_coordinate_Ioc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    HasLaw (fun ω => (Z ω ∩ planarCoordinateSet (Ioc a b) (Ioc c d)).encard.toNat)
      (poissonMeasure ⟨(b - a) * (d - c), mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)⟩) P := by
  let S := planarCoordinateSet (Ioc a b) (Ioc c d)
  have hS : MeasurableSet S := measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
  have harea : 0 ≤ (b - a) * (d - c) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
  have hvol : (volume : Measure Plane) S = ENNReal.ofReal ((b - a) * (d - c)) := by
    rw [volume_planarCoordinateSet_Ioc, ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
  have hfin : (volume : Measure Plane) S < ∞ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  have hmean : ((volume : Measure Plane) S).toNNReal = ⟨(b - a) * (d - c), harea⟩ := by
    apply NNReal.eq
    rw [ENNReal.coe_toNNReal_eq_toReal, hvol, ENNReal.toReal_ofReal harea]
    rfl
  have h := hZ.hasLaw_natCount hS hfin
  rw [hmean] at h
  exact h

end ParetoPeeling
