import ParetoPeeling.Steps.Sec3.HammersleySourceSurvival
import ParetoPeeling.Steps.Sec3.HammersleyRemovedSinkGrowth

/-! # Spatial growth of Poisson strip counts

In expanding spatial rays, the difference between counts in two planar strips
with different widths grows linearly at the difference of their widths.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- A planar strip count, normalized by the spatial cutoff, tends almost
surely to the strip width. -/
theorem IsPoissonPointProcess.ae_planarStrip_spatial_normalized
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (a b : ℝ) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      ((Z ω ∩ planarCoordinateSet (Ioc a b) (Ioc 0 ((n : ℝ) + 1))).encard.toNat : ℝ) /
        ((n : ℝ) + 1)) atTop (𝓝 (b - a)) := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let N (n : ℕ) (ω : Ω) :=
    (Z ω ∩ planarCoordinateSet (Ioc a b) (Ioc 0 ((n : ℝ) + 1))).encard.toNat
  have hc : 0 ≤ b - a := sub_nonneg.mpr hab
  have hm (n : ℕ) : Measurable (N n) := by
    have hB : MeasurableSet (planarCoordinateSet (Ioc a b) (Ioc 0 ((n : ℝ) + 1))) :=
      measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
    have hfin : (volume : Measure Plane) (planarCoordinateSet (Ioc a b) (Ioc 0 ((n : ℝ) + 1))) < ∞ := by
      rw [volume_planarCoordinateSet_Ioc]
      finiteness
    exact Measurable.of_discrete.comp (hZ.measurable_encard_inter _ hB hfin)
  have hlaw (n : ℕ) : P.map (N n) =
      poissonMeasure ⟨(b - a) * ((n : ℝ) + 1), mul_nonneg hc (by positivity)⟩ := by
    have h := (hZ.hasLaw_natCount_coordinate_Ioc a b 0 ((n : ℝ) + 1) hab (by positivity)).map_eq
    simpa only [sub_zero] using h
  exact poisson_normalized_ae_tendsto P N (b - a) hc hm hlaw

/-- If one planar strip is wider than another, its count eventually exceeds
the other by any prescribed finite amount. -/
theorem IsPoissonPointProcess.ae_planarStrip_spatial_count_gap
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hwidth : d - c < b - a) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      (Z ω ∩ planarCoordinateSet (Ioc c d) (Ioc 0 ((n : ℝ) + 1))).encard.toNat + K <
        (Z ω ∩ planarCoordinateSet (Ioc a b) (Ioc 0 ((n : ℝ) + 1))).encard.toNat := by
  filter_upwards [hZ.ae_planarStrip_spatial_normalized a b hab,
    hZ.ae_planarStrip_spatial_normalized c d hcd] with ω hA hB
  have hlim : Tendsto (fun n : ℕ =>
      (((Z ω ∩ planarCoordinateSet (Ioc a b) (Ioc 0 ((n : ℝ) + 1))).encard.toNat : ℝ) -
        ((Z ω ∩ planarCoordinateSet (Ioc c d) (Ioc 0 ((n : ℝ) + 1))).encard.toNat : ℝ)) /
          ((n : ℝ) + 1)) atTop (𝓝 ((b - a) - (d - c))) := by
    convert hA.sub hB using 1
    funext n
    ring
  intro K
  filter_upwards [eventually_gt_of_normalized_tendsto (sub_pos.mpr hwidth) hlim (K : ℝ)] with n hn
  have hn' : (((Z ω ∩ planarCoordinateSet (Ioc c d) (Ioc 0 ((n : ℝ) + 1))).encard.toNat : ℝ) + K) <
      ((Z ω ∩ planarCoordinateSet (Ioc a b) (Ioc 0 ((n : ℝ) + 1))).encard.toNat : ℝ) := by linarith
  exact_mod_cast hn'

end ParetoPeeling
