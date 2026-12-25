import ParetoPeeling.Steps.Sec3.HammersleyConfigurationStationarity
import ParetoPeeling.Steps.Sec3.HammersleyCoupledCloudSinks
import ParetoPeeling.Steps.Sec3.HammersleyChronologicalBridge

/-! # Encoding coupled Hammersley events

The common marked cloud projects to the ordinary event encoding for each
of its lower and upper particle evolutions.
-/

open Set MeasureTheory ProbabilityTheory Filter
namespace ParetoPeeling

/-- Lower evolution turns both sink marks into the ordinary sink mark. -/
noncomputable def hammersleyLowerEventPoint (p : ℝ × ℝ) : Plane :=
  pt p.1 (if p.2 = -2 then -1 else p.2)

/-- Upper evolution retains the common event location. -/
noncomputable def hammersleyUpperEventPoint (p : ℝ × ℝ) : Plane := pt p.1 p.2

/-- The lower projection of a common event has the ordinary event encoding. -/
theorem hammersleyLowerEventPoint_coupledMark (δ : ℝ) (hδ : 0 < δ) (z : Plane) :
    hammersleyLowerEventPoint (hammersleyCoupledCloudMark δ z) = hammersleyEventPoint z := by
  have hneg : -(δ⁻¹) < 0 := neg_lt_zero.mpr (inv_pos.mpr hδ)
  by_cases h1 : z 1 ≤ -(δ⁻¹)
  · have hz : z 1 ≤ 0 := (h1.trans hneg.le)
    simp [hammersleyLowerEventPoint, hammersleyCoupledCloudMark, hammersleyEventPoint, h1, hz]
  · by_cases hz : z 1 ≤ 0
    · simp [hammersleyLowerEventPoint, hammersleyCoupledCloudMark, hammersleyEventPoint, h1, hz]
    · have hn : z 1 ≠ -2 := by linarith
      simp [hammersleyLowerEventPoint, hammersleyCoupledCloudMark, hammersleyEventPoint, h1, hz, hn]

/-- After removing lower-only sinks, the upper projection has the ordinary
event encoding. -/
theorem hammersleyUpperEventPoint_coupledMark (δ : ℝ) (z : Plane)
    (h : -(δ⁻¹) < z 1) :
    hammersleyUpperEventPoint (hammersleyCoupledCloudMark δ z) = hammersleyEventPoint z := by
  have h1 : ¬ z 1 ≤ -(δ⁻¹) := not_le.mpr h
  by_cases hz : z 1 ≤ 0 <;>
    simp [hammersleyUpperEventPoint, hammersleyCoupledCloudMark, hammersleyEventPoint, h1, hz]

/-- At a nonnegative cutoff, the common event mark lies on the left ray
exactly when its original spatial coordinate does. -/
theorem hammersleyCoupledCloudMark_le_iff (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L) (z : Plane) :
    (hammersleyCoupledCloudMark δ z).2 ≤ L ↔ z 1 ≤ L := by
  have hneg : -(δ⁻¹) < 0 := neg_lt_zero.mpr (inv_pos.mpr hδ)
  by_cases h1 : z 1 ≤ -(δ⁻¹)
  · have hz : z 1 ≤ L := h1.trans (hneg.le.trans hL)
    simp [hammersleyCoupledCloudMark, h1, hz, show (-2 : ℝ) ≤ L by linarith]
  · by_cases hz : z 1 ≤ 0
    · have hzL : z 1 ≤ L := hz.trans hL
      simp [hammersleyCoupledCloudMark, h1, hz, hzL, show (-1 : ℝ) ≤ L by linarith]
    · simp [hammersleyCoupledCloudMark, h1, hz]

/-- The lower cutoff events are exactly the ordinary marked events from the
full sink strip. -/
theorem hammersleyLowerEventPoint_image (Z : Set Plane) (T L γ δ : ℝ)
    (hδ : 0 < δ) (hL : 0 ≤ L) :
    hammersleyEventPoint '' (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-γ⁻¹) L)) =
      hammersleyLowerEventPoint ''
        (hammersleyCoupledPoissonEvents Z T γ δ ∩ {p | p.2 ≤ L}) := by
  ext w
  simp only [Set.mem_image, Set.mem_inter_iff, planarCoordinateSet, Set.mem_setOf_eq, Set.mem_Ioc,
    hammersleyCoupledPoissonEvents]
  constructor
  · rintro ⟨z, ⟨hz, ⟨ht0, htT⟩, hzγ, hzL⟩, rfl⟩
    refine ⟨hammersleyCoupledCloudMark δ z, ⟨⟨z, ⟨hz, ht0, htT, ?_⟩, rfl⟩, ?_⟩, ?_⟩
    · simpa only [one_div] using hzγ
    · exact (hammersleyCoupledCloudMark_le_iff δ L hδ hL z).mpr hzL
    · exact hammersleyLowerEventPoint_coupledMark δ hδ z
  · rintro ⟨_, ⟨⟨z, ⟨hz, ht0, htT, hzγ⟩, rfl⟩, hzL⟩, rfl⟩
    refine ⟨z, ⟨hz, ⟨ht0, htT⟩, ?_, ?_⟩, ?_⟩
    · simpa only [one_div] using hzγ
    · exact (hammersleyCoupledCloudMark_le_iff δ L hδ hL z).mp hzL
    · exact (hammersleyLowerEventPoint_coupledMark δ hδ z).symm

/-- The upper cutoff events are exactly the ordinary marked events from the
shared sink strip; lower-only sinks are omitted. -/
theorem hammersleyUpperEventPoint_image (Z : Set Plane) (T L γ δ : ℝ)
    (hγ : 0 < γ) (hγδ : γ ≤ δ) (hL : 0 ≤ L) :
    hammersleyEventPoint '' (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-δ⁻¹) L)) =
      hammersleyUpperEventPoint ''
        (hammersleyCoupledPoissonEvents Z T γ δ ∩ {p | p.2 ≤ L ∧ p.2 ≠ -2}) := by
  have hδ : 0 < δ := hγ.trans_le hγδ
  have hinv : δ⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ hγδ
  have hbounds : -γ⁻¹ ≤ -δ⁻¹ := neg_le_neg hinv
  ext w
  simp only [Set.mem_image, Set.mem_inter_iff, planarCoordinateSet, Set.mem_setOf_eq, Set.mem_Ioc,
    hammersleyCoupledPoissonEvents]
  constructor
  · rintro ⟨z, ⟨hz, ⟨ht0, htT⟩, hzδ, hzL⟩, rfl⟩
    refine ⟨hammersleyCoupledCloudMark δ z, ⟨⟨z, ⟨hz, ht0, htT, ?_⟩, rfl⟩, ?_, ?_⟩, ?_⟩
    · simpa only [one_div] using (lt_of_le_of_lt hbounds hzδ)
    · exact (hammersleyCoupledCloudMark_le_iff δ L hδ hL z).mpr hzL
    · intro he
      have hh := (hammersleyCoupledCloudMark_eq_removed δ z).mp he
      simp only [one_div] at hh
      exact (not_le.mpr hzδ) hh
    · exact hammersleyUpperEventPoint_coupledMark δ z hzδ
  · rintro ⟨_, ⟨⟨z, ⟨hz, ht0, htT, _⟩, rfl⟩, hzL, hnot⟩, rfl⟩
    have hzδ : -δ⁻¹ < z 1 := by
      apply lt_of_not_ge
      intro hle
      apply hnot
      apply (hammersleyCoupledCloudMark_eq_removed δ z).mpr
      simpa only [one_div] using hle
    refine ⟨z, ⟨hz, ⟨ht0, htT⟩, hzδ, ?_⟩, ?_⟩
    · exact (hammersleyCoupledCloudMark_le_iff δ L hδ hL z).mp hzL
    · exact (hammersleyUpperEventPoint_coupledMark δ z hzδ).symm

/-- Decoding a lower projected mark gives the lower coupled event. -/
theorem hammersleyLowerEventPoint_decode (p : ℝ × ℝ) :
    hammersleyEventOfData (hammersleyEventData (hammersleyLowerEventPoint p)) =
      (hammersleyCoupledEventOfMark p.2).lower := by
  by_cases h2 : p.2 = -2
  · simp [hammersleyEventData, hammersleyLowerEventPoint, hammersleyEventOfData,
      hammersleyCoupledEventOfMark, HammersleyCoupledEvent.lower, h2]
  · by_cases h1 : p.2 = -1 <;>
      simp [hammersleyEventData, hammersleyLowerEventPoint, hammersleyEventOfData,
        hammersleyCoupledEventOfMark, HammersleyCoupledEvent.lower, h2, h1]

/-- Decoding an upper projected mark gives the upper coupled event when the
mark is retained. -/
theorem hammersleyUpperEventPoint_decode (p : ℝ × ℝ) (h : p.2 ≠ -2) :
    some (hammersleyEventOfData (hammersleyEventData (hammersleyUpperEventPoint p))) =
      (hammersleyCoupledEventOfMark p.2).upper := by
  by_cases h1 : p.2 = -1 <;>
    simp [hammersleyEventData, hammersleyUpperEventPoint, hammersleyEventOfData,
      hammersleyCoupledEventOfMark, HammersleyCoupledEvent.upper, h, h1]

/-- The lower coupled event list is the decoded lower point list. -/
theorem hammersleyCoupledEvents_lower_eq (xs : List (ℝ × ℝ)) :
    (xs.map (fun p => hammersleyCoupledEventOfMark p.2)).map HammersleyCoupledEvent.lower =
      (xs.map hammersleyLowerEventPoint).map (fun z => hammersleyEventOfData (hammersleyEventData z)) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro p _
  exact (hammersleyLowerEventPoint_decode p).symm

/-- The upper coupled event list is the decoded point list after removing
lower-only sinks. -/
theorem hammersleyCoupledEvents_upper_eq (xs : List (ℝ × ℝ)) :
    (xs.map (fun p => hammersleyCoupledEventOfMark p.2)).filterMap HammersleyCoupledEvent.upper =
      ((xs.filter (fun p => decide (p.2 ≠ -2))).map hammersleyUpperEventPoint).map
        (fun z => hammersleyEventOfData (hammersleyEventData z)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, List.filterMap_cons, List.filter_cons, decide_eq_true_eq]
    by_cases hp : p.2 = -2
    · have hevent : (hammersleyCoupledEventOfMark p.2).upper = none := by
        simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.upper, hp]
      rw [hevent]
      simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte]
      exact ih
    · have hevent := hammersleyUpperEventPoint_decode p hp
      rw [← hevent]
      simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte, List.map_cons, ih]

end ParetoPeeling
