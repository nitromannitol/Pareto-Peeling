import ParetoPeeling.Steps.Sec3.HammersleyIsolatedExistence

/-! # Ranked and isolated particles in the same cloud

The ranked particle born at the first removed sink lies to the left of the
isolated particle, at any fixed time when both witnesses exist.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
namespace ParetoPeeling

/-- The removed-sink-ranked discrepancy lies to the left of the isolated
discrepancy at the same time in the common planar cloud. -/
theorem HammersleyCoupledRankWitness.le_isolated
    {Z : Set Plane} {T γ δ d c : ℝ} (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (htime : ∀ x ∈ Z, ∀ y ∈ Z, x 0 = y 0 → x = y)
    (hspace : ∀ x ∈ Z, ∀ y ∈ Z, x 1 = y 1 → x = y)
    (hd : HammersleyCoupledRankWitness Z T γ δ
      (Z ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat d)
    (hc : HammersleyIsolatedWitness Z T γ δ c) : d ≤ c := by
  classical
  obtain ⟨hA, hB, hE, ht, R, hR, hdR, hdmem, hdrank⟩ := hd
  obtain ⟨hA', hE', ht', S, hS, hcnot, hceq⟩ := hc
  let M := max R S
  have hRM : R ≤ M := le_max_left _ _
  have hSM : S ≤ M := le_max_right _ _
  have hM : 0 ≤ M := hR.trans hRM
  let A := hammersleyPoissonSources Z γ
  let B := hammersleyPoissonSources Z δ
  let E := hammersleyCoupledPoissonEvents Z T γ δ
  let D (r : ℝ) := hammersleyCoupledCloudUpper B hB E hE ht r \
    hammersleyCoupledCloudLower A hA E hE ht r
  change d ∈ D R at hdmem
  change ((D R).filter (fun y => y ≤ d)).card = _ at hdrank
  have hdM : d ∈ D M := by
    have h := hammersleyCoupledCloud_discrepancies_filter A B hA hB E hE ht hR hRM
    change (D M).filter (fun y => y ≤ R) = D R at h
    rw [← h] at hdmem
    exact (Finset.mem_filter.mp hdmem).1
  have hrankM : ((D M).filter (fun y => y ≤ d)).card =
      hammersleyRemovedSinkCount (hammersleyCoupledCloudEvents E hE ht M) := by
    rw [hammersleyCoupledCloud_discrepancies_filter_of_le A B hA hB E hE ht hR hRM hdR,
      hdrank, hammersleyCoupledCloud_removedSinkCount Z T γ δ M hM htime hE ht]
  have hδ : 0 < δ := hγ.trans_le hγδ
  have hfA := hammersleyCoupledLower_origin_fresh Z T γ δ M hγδ hδ hspace hA hB hE ht
  have hstable := hammersleyCoupledCloudLower_isolated_consistent A hA E hE ht S M c hS hSM
    hfA hcnot hceq
  let A₀ := (hA M).toFinset
  let B₀ := (hB M).toFinset
  let events := hammersleyCoupledCloudEvents E hE ht M
  have hAB : A₀ ⊆ B₀ := by
    intro x hx
    have hx' : x ∈ A ∩ Iic M := by simpa [A₀] using hx
    have hxB : x ∈ B ∩ Iic M := ⟨hammersleyPoissonSources_mono Z hγδ hx'.1, hx'.2⟩
    simpa [B₀] using hxB
  have hzero : (0 : ℝ) ∉ A₀ := by
    intro hx
    have hx' : (0 : ℝ) ∈ A ∩ Iic M := by simpa [A₀] using hx
    exact (lt_irrefl (0 : ℝ)) (hammersleyPoissonSources_subset_Ioi Z γ hx'.1)
  have hfB : HammersleySinkEventsFresh B₀ (events.filterMap HammersleyCoupledEvent.upper) :=
    hammersleyCoupledUpper_updates_fresh Z T γ δ M hδ hspace hB hE ht
  have hcM : c ∉ hammersleySinkEvolve A₀ (events.map HammersleyCoupledEvent.lower) := hstable.1
  have hceqM : hammersleySinkEvolve (insert 0 A₀) (events.map HammersleyCoupledEvent.lower) =
      insert c (hammersleySinkEvolve A₀ (events.map HammersleyCoupledEvent.lower)) := by
    simpa only [hammersleyCoupledCloudLower, HammersleyLeftFinite.insert_toFinset hA 0 M hM,
      A₀, events, A, E] using hstable.2
  have hdM' : d ∈ hammersleySinkEvolve B₀ (events.filterMap HammersleyCoupledEvent.upper) \
      hammersleySinkEvolve A₀ (events.map HammersleyCoupledEvent.lower) := hdM
  have hrankM' : (((hammersleySinkEvolve B₀ (events.filterMap HammersleyCoupledEvent.upper)) \
      (hammersleySinkEvolve A₀ (events.map HammersleyCoupledEvent.lower))).filter
      (fun y => y ≤ d)).card = hammersleyRemovedSinkCount events := hrankM
  exact hammersley_thinnedSink_removedRank_le_isolated events A₀ B₀ hAB 0 c d hzero
    hfB hfA hcM hceqM hdM' hrankM'

end ParetoPeeling
