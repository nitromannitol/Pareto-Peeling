import ParetoPeeling.Steps.Sec3.HammersleyCoupledUpdateCloud

/-! # Stationary particles below a characteristic

On a spatial ray strictly below the characteristic, stationary particles
are eventually present in the source-free planar evolution.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace ParetoPeeling

/-- A planar Poisson cloud almost surely has no points on either coordinate
axis. -/
theorem IsPoissonPointProcess.ae_avoids_coordinate_axes
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) :
    ∀ᵐ ω ∂P, ∀ z ∈ Z ω, z 0 ≠ 0 ∧ z 1 ≠ 0 := by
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
    hZ.ae_inter_eq_empty_of_measure_eq_zero hE1 hzero1] with ω h0 h1 z hz
  constructor
  · intro hz0
    have hm : z ∈ Z ω ∩ E0 := ⟨hz, by simp [E0, planarCoordinateSet, hz0]⟩
    rw [h0] at hm
    exact hm
  · intro hz1
    have hm : z ∈ Z ω ∩ E1 := ⟨hz, by simp [E1, planarCoordinateSet, hz1]⟩
    rw [h1] at hm
    exact hm

/-- Stationary particles on a fixed subcharacteristic ray eventually lie in
the source-free square evolution almost surely. -/
theorem IsPoissonPointProcess.ae_stationary_subset_empty_below_characteristic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ q : ℝ) (hγ : 0 < γ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hchar : q < 1 / (γ * γ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ (hA : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) γ))
        (_hB : HammersleyLeftFinite (hammersleyPoissonSources (Z ω) (γ + 1)))
        (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1)))
        (htE : ∀ p ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1),
          ∀ q ∈ hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1), p.1 = q.1 → p = q)
        (hU : HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates (Z ω) ((n : ℝ) + 1)))
        (htU : ∀ p ∈ hammersleyPoissonUpdates (Z ω) ((n : ℝ) + 1),
          ∀ q ∈ hammersleyPoissonUpdates (Z ω) ((n : ℝ) + 1), p.1 = q.1 → p = q),
      (hammersleyCoupledCloudLower (hammersleyPoissonSources (Z ω) γ) hA
        (hammersleyCoupledPoissonEvents (Z ω) ((n : ℝ) + 1) γ (γ + 1)) hE htE ((n : ℝ) + 1)).filter
        (fun y => y ≤ q * ((n : ℝ) + 1)) ⊆
      hammersleyCloudTruncated ∅ hammersleyLeftFinite_empty
        (hammersleyPoissonUpdates (Z ω) ((n : ℝ) + 1)) hU htU ((n : ℝ) + 1) := by
  let t : ℕ → ℝ := fun n => (n : ℝ) + 1
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop.2
    intro x
    obtain ⟨m, hm⟩ := exists_nat_gt x
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [t]
    linarith
  have hiso (n : ℕ) := hZ.ae_hammersleyIsolatedLocation_spec (t n) γ (by dsimp [t]; positivity) hγ
  have hcoord := prop31NoTiesStep_holds Ω P Z volume hZ (by
    intro K hK
    refine ⟨1, fun B hB hBK => ?_⟩
    simp)
  filter_upwards [hZ.ae_isolated_above_characteristic_slope γ q hγ hchar t ht,
    ae_all_iff.2 hiso, hcoord, hZ.ae_avoids_coordinate_axes] with ω hv hi hc haxes
  have hspace : ∀ x ∈ Z ω, ∀ y ∈ Z ω, x 1 = y 1 → x = y :=
    fun x hx y hy he => hc x hx y hy (Or.inr he)
  filter_upwards [hv] with n hn
  intro hA hB hE htE hU htU
  let T := (n : ℝ) + 1
  let r := q * T
  have hT : 0 < T := by dsimp [T]; positivity
  have hr : 0 ≤ r := mul_nonneg hq hT.le
  have hrT : r ≤ T := by dsimp [r]; nlinarith
  have hrc : r < hammersleyIsolatedLocation (Z ω) T γ := hn
  have hsub := (hi n).stationary_subset_empty_below hγ (by linarith : γ ≤ γ + 1)
    hspace haxes hB hU htU r hr hrc hA hE htE
  have hstat := hammersleyCoupledCloudLower_filter (hammersleyPoissonSources (Z ω) γ) hA
    (hammersleyCoupledPoissonEvents (Z ω) T γ (γ + 1)) hE htE hr hrT
  have hchain := hammersleyCloudTruncated_filter ∅ hammersleyLeftFinite_empty
    (hammersleyPoissonUpdates (Z ω) T) hU htU hrT
  rw [← hstat, ← hchain] at hsub
  exact hsub.trans (Finset.filter_subset _ _)

end ParetoPeeling
