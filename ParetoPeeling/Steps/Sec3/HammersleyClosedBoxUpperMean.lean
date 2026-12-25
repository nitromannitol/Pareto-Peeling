import ParetoPeeling.Steps.Sec3.HammersleyPoissonUpperMean
import ParetoPeeling.Steps.Sec4.Lemma42

/-! # The upper mean bound on closed boxes

A planar Poisson cloud almost surely avoids coordinate axes, so the
half-open-box chain bound also holds for the closed box.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ParetoPeeling

/-- A unit-intensity Poisson cloud almost surely gives the same point set
in a closed positive rectangle and its half-open counterpart. -/
theorem poisson_rect_eq_coordinate_Ioc_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Set Plane)
    (hZ : IsPoissonPointProcess P Z volume) (T L : ℝ) :
    ∀ᵐ ω ∂P, Z ω ∩ rect 0 (pt T L) =
      Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc 0 L) := by
  let E0 := planarCoordinateSet {0} Set.univ
  let E1 := planarCoordinateSet Set.univ {0}
  have hE0 : MeasurableSet E0 := measurableSet_planarCoordinateSet (measurableSet_singleton _) MeasurableSet.univ
  have hE1 : MeasurableSet E1 := measurableSet_planarCoordinateSet MeasurableSet.univ (measurableSet_singleton _)
  have hzero0 : (volume : Measure Plane) E0 = 0 := by
    change volume {z : Plane | z 0 ∈ ({0} : Set ℝ) ∧ z 1 ∈ (Set.univ : Set ℝ)} = 0
    rw [volume_coordBox (measurableSet_singleton _) MeasurableSet.univ, measure_singleton, zero_mul]
  have hzero1 : (volume : Measure Plane) E1 = 0 := by
    change volume {z : Plane | z 0 ∈ (Set.univ : Set ℝ) ∧ z 1 ∈ ({0} : Set ℝ)} = 0
    rw [volume_coordBox MeasurableSet.univ (measurableSet_singleton _), measure_singleton, mul_zero]
  filter_upwards [hZ.ae_inter_eq_empty_of_measure_eq_zero hE0 hzero0,
    hZ.ae_inter_eq_empty_of_measure_eq_zero hE1 hzero1] with ω h0 h1
  have hn0 (z : Plane) (hz : z ∈ Z ω) : z 0 ≠ 0 := by
    intro hz0
    have hm : z ∈ Z ω ∩ E0 := ⟨hz, by simp [E0, planarCoordinateSet, hz0]⟩
    rw [h0] at hm
    exact hm
  have hn1 (z : Plane) (hz : z ∈ Z ω) : z 1 ≠ 0 := by
    intro hz1
    have hm : z ∈ Z ω ∩ E1 := ⟨hz, by simp [E1, planarCoordinateSet, hz1]⟩
    rw [h1] at hm
    exact hm
  ext z
  simp only [mem_inter_iff, rect, mem_setOf_eq, PiLp.zero_apply, pt_zero, pt_one,
    planarCoordinateSet, mem_Ioc]
  constructor
  · rintro ⟨hz, hz0, hzT, hz1, hzL⟩
    exact ⟨hz, ⟨lt_of_le_of_ne hz0 (Ne.symm (hn0 z hz)), hzT⟩,
      lt_of_le_of_ne hz1 (Ne.symm (hn1 z hz)), hzL⟩
  · rintro ⟨hz, ⟨hz0, hzT⟩, hz1, hzL⟩
    exact ⟨hz, hz0.le, hzT, hz1.le, hzL⟩

/-- The expected longest chain in a closed positive Poisson rectangle is at
most `rate * L + T / rate`. -/
theorem poisson_planar_chain_mean_rect_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Set Plane)
    (hZ : IsPoissonPointProcess P Z volume) (T L rate : ℝ)
    (hT : 0 < T) (hL : 0 < L) (hrate : 0 < rate) :
    (∫ ω, ((longestChain (Z ω ∩ rect 0 (pt T L))).toNat : ℝ) ∂P) ≤
      rate * L + T / rate := by
  calc
    _ = ∫ ω, ((longestChain (Z ω ∩ planarCoordinateSet (Ioc 0 T) (Ioc 0 L))).toNat : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [poisson_rect_eq_coordinate_Ioc_ae P Z hZ T L] with ω hω
      rw [hω]
    _ ≤ _ := poisson_planar_chain_mean_Ioc_le P Z hZ T L rate hT hL hrate

end ParetoPeeling
