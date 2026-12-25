import ParetoPeeling.Steps.Sec3.HammersleyVelocityInterpolation

/-! # Growth of the removed-sink process

The positive-intensity removed-sink process has infinitely many points in
the positive time direction almost surely.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The removed-sink count, normalized by time, converges almost surely to
its intensity. -/
theorem IsPoissonPointProcess.ae_removedSinkCount_normalized
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      ((Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 (1 / γ - 1 / δ)) := by
  letI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let c := 1 / γ - 1 / δ
  have hc : 0 ≤ c := sub_nonneg.mpr (one_div_le_one_div_of_le hγ hγδ.le)
  let N : ℕ → Ω → ℕ := fun n ω =>
    (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat
  have hm (n : ℕ) : Measurable (N n) := by
    have hB : MeasurableSet (hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)) :=
      measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
    have hfin : (volume : Measure Plane) (hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)) < ∞ := by
      rw [hammersleyRemovedSinkStrip, volume_planarCoordinateSet_Ioc]
      finiteness
    exact Measurable.of_discrete.comp (hZ.measurable_encard_inter _ hB hfin)
  have hlaw (n : ℕ) : P.map (N n) = poissonMeasure ⟨c * ((n : ℝ) + 1), mul_nonneg hc (by positivity)⟩ := by
    have h := (hZ.hasLaw_removedSinkStrip γ δ ((n : ℝ) + 1) hγ hγδ.le (by positivity)).map_eq
    change P.map (N n) = _ at h
    convert h using 1
    congr 1
    apply NNReal.eq
    change c * ((n : ℝ) + 1) = ((n : ℝ) + 1) * c
    ring
  exact poisson_normalized_ae_tendsto P N c hc hm hlaw

/-- The removed-sink count tends to infinity along integer times. -/
theorem IsPoissonPointProcess.ae_removedSinkCount_tendsto_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat) atTop atTop := by
  have hc : 0 < 1 / γ - 1 / δ := sub_pos.mpr (one_div_lt_one_div_of_lt hγ hγδ)
  filter_upwards [hZ.ae_removedSinkCount_normalized γ δ hγ hγδ] with ω hω
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_gt_of_normalized_tendsto hc hω (k : ℝ)] with n hn
  exact_mod_cast (le_of_lt hn)

/-- Eventually the removed-sink-ranked location is a positive discrepancy
rather than the boundary location. -/
theorem IsPoissonPointProcess.ae_hammersleyRankLocation_eventually_positive
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, 0 < hammersleyRankLocation (Z ω) ((n : ℝ) + 1) γ δ := by
  have hspec (n : ℕ) := hZ.ae_hammersleyRankLocation_spec ((n : ℝ) + 1) γ δ (by positivity) hγ hγδ
  filter_upwards [hZ.ae_removedSinkCount_tendsto_atTop γ δ hγ hγδ, ae_all_iff.2 hspec] with ω hc hs
  have hlarge : ∀ᶠ (n : ℕ) in atTop, 1 ≤
      (Z ω ∩ hammersleyRemovedSinkStrip γ δ ((n : ℝ) + 1)).encard.toNat := (tendsto_atTop.1 hc) 1
  filter_upwards [hlarge] with n hn
  rcases hs n with ⟨hk, _⟩ | ⟨_, hd⟩
  · omega
  · exact hd.pos (hγ.trans hγδ)

end ParetoPeeling
