import ParetoPeeling.Steps.Sec3.HammersleyRankedTimeOrder

/-! # Fresh updates in the coupled planar cloud

Distinct spatial coordinates in the planar cloud make every ordinary
update fresh for the coupled source configuration.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace ParetoPeeling

/-- Ordinary updates in the upper projection are exactly the non-sink marks. -/
theorem hammersleyCoupledUpper_updates (xs : List (ℝ × ℝ)) :
    hammersleySinkUpdates ((xs.map (fun p => hammersleyCoupledEventOfMark p.2)).filterMap
      HammersleyCoupledEvent.upper) =
      (xs.filter (fun p => decide (p.2 ≠ -2 ∧ p.2 ≠ -1))).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, List.filterMap_cons, List.filter_cons, decide_eq_true_eq]
    by_cases h2 : p.2 = -2
    · have hevent : (hammersleyCoupledEventOfMark p.2).upper = none := by
        simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.upper, h2]
      rw [hevent]
      simp only [h2, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      exact ih
    · by_cases h1 : p.2 = -1
      · have hevent : (hammersleyCoupledEventOfMark p.2).upper = some .sink := by
          simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.upper, h1]
        rw [hevent]
        simp only [h1, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hammersleySinkUpdates]
        exact ih
      · have hevent : (hammersleyCoupledEventOfMark p.2).upper = some (.update p.2) := by
          simp [hammersleyCoupledEventOfMark, HammersleyCoupledEvent.upper, h2, h1]
        rw [hevent]
        simp only [h2, h1, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          List.map_cons, hammersleySinkUpdates, ih]

/-- A mark different from both sink marks is a positive update at the
original point's spatial coordinate. -/
theorem hammersleyCoupledCloudMark_update (δ : ℝ) (hδ : 0 < δ) (z : Plane)
    (h2 : (hammersleyCoupledCloudMark δ z).2 ≠ -2)
    (h1 : (hammersleyCoupledCloudMark δ z).2 ≠ -1) :
    0 < z 1 ∧ (hammersleyCoupledCloudMark δ z).2 = z 1 := by
  have hneg : -δ⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hδ)
  by_cases hz : z 1 ≤ -δ⁻¹
  · apply False.elim
    apply h2
    simp [hammersleyCoupledCloudMark, hz]
  · by_cases hz0 : z 1 ≤ 0
    · apply False.elim
      apply h1
      simp [hammersleyCoupledCloudMark, hz, hz0]
    · exact ⟨lt_of_not_ge hz0, by simp [hammersleyCoupledCloudMark, hz, hz0]⟩

/-- Under distinct spatial coordinates, projected updates are distinct and
avoid every initial source particle. -/
theorem hammersleyCoupledUpper_updates_fresh
    (Z : Set Plane) (T γ δ R : ℝ) (hδ : 0 < δ)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 1 = y 1 → x = y)
    (hB : HammersleyLeftFinite (hammersleyPoissonSources Z δ))
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q) :
    HammersleySinkEventsFresh (hB R).toFinset
      ((hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R).filterMap
        HammersleyCoupledEvent.upper) := by
  classical
  let E := hammersleyCoupledPoissonEvents Z T γ δ
  let xs := hammersleyOrderedUpdates E hE hties R
  let ys := xs.filter (fun p => decide (p.2 ≠ -2 ∧ p.2 ≠ -1))
  have hxs : xs.Nodup := (pairwise_hammersleyOrderedUpdates E hE hties R).imp
    (fun hpq he => (ne_of_lt hpq) (congrArg Prod.fst he))
  have hys : ys.Nodup := hxs.filter _
  have hrep (p : ℝ × ℝ) (hp : p ∈ ys) :
      ∃ z ∈ Z, 0 < z 0 ∧ 0 < z 1 ∧ hammersleyCoupledCloudMark δ z = p ∧ z 1 = p.2 := by
    have hp' := List.mem_filter.mp hp
    have hpE := ((mem_hammersleyOrderedUpdates E hE hties R p).mp hp'.1).1
    have hmarks : p.2 ≠ -2 ∧ p.2 ≠ -1 := of_decide_eq_true hp'.2
    obtain ⟨z, ⟨hz, ht0, _, _⟩, rfl⟩ := hpE
    have hzmark := hammersleyCoupledCloudMark_update δ hδ z hmarks.1 hmarks.2
    exact ⟨z, hz, ht0, hzmark.1, rfl, hzmark.2.symm⟩
  have hnd : (ys.map Prod.snd).Nodup := by
    apply (List.nodup_map_iff_inj_on hys).mpr
    intro p hp q hq hpq
    obtain ⟨z, hz, _, _, hzp, hzx⟩ := hrep p hp
    obtain ⟨w, hw, _, _, hwq, hwx⟩ := hrep q hq
    have hzw : z = w := hcoord z hz w hw (hzx.trans (hpq.trans hwx.symm))
    rw [← hzp, ← hwq, hzw]
  have hinit : ∀ x ∈ ys.map Prod.snd, x ∉ (hB R).toFinset := by
    intro x hx hsrc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, ht0, _, _, hzx⟩ := hrep p hp
    have hsrc'' : p.2 ∈ hammersleyPoissonSources Z δ ∩ Iic R := by simpa using hsrc
    have hsrc' : p.2 ∈ hammersleyPoissonSources Z δ := hsrc''.1
    obtain ⟨w, ⟨hw, _, hwtime, _⟩, hwx⟩ := hsrc'
    have hzw : z = w := hcoord z hz w hw (hzx.trans hwx.symm)
    have heq := congrArg (fun p : Plane => p 0) hzw
    linarith
  apply hammersleySinkEventsFresh_of_nodup
  · change (hammersleySinkUpdates ((xs.map (fun p => hammersleyCoupledEventOfMark p.2)).filterMap
      HammersleyCoupledEvent.upper)).Nodup
    rw [hammersleyCoupledUpper_updates]
    exact hnd
  · intro x hx
    apply hinit x
    change x ∈ hammersleySinkUpdates ((xs.map (fun p => hammersleyCoupledEventOfMark p.2)).filterMap
      HammersleyCoupledEvent.upper) at hx
    rwa [hammersleyCoupledUpper_updates] at hx

/-- A property of initial particles and all update locations is preserved
by sink-driven evolution. -/
theorem hammersleySinkEvolve_property {α : Type} [LinearOrder α]
    (P : α → Prop) (A : Finset α) (events : List (HammersleySinkEvent α))
    (hA : ∀ x ∈ A, P x) (hupdates : ∀ x ∈ hammersleySinkUpdates events, P x) :
    ∀ x ∈ hammersleySinkEvolve A events, P x := by
  induction events generalizing A with
  | nil => exact hA
  | cons e es ih =>
    cases e with
    | update y =>
      apply ih (hammersleyUpdate A y)
      · intro x hx
        rcases Finset.mem_insert.mp (hammersleyUpdate_subset_insert A y hx) with rfl | hxA
        · exact hupdates x (by simp [hammersleySinkUpdates])
        · exact hA x hxA
      · intro x hx
        exact hupdates x (by simp [hammersleySinkUpdates, hx])
    | sink =>
      apply ih (hammersleySink A)
      · intro x hx
        exact hA x (hammersleySink_subset A hx)
      · exact hupdates

/-- Every particle in the upper coupled cutoff lies on the positive
half-line. -/
theorem hammersleyCoupledCloudUpper_pos
    (Z : Set Plane) (T γ δ R : ℝ) (hδ : 0 < δ)
    (hB : HammersleyLeftFinite (hammersleyPoissonSources Z δ))
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q) :
    ∀ x ∈ hammersleyCoupledCloudUpper (hammersleyPoissonSources Z δ) hB
      (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R, 0 < x := by
  let E := hammersleyCoupledPoissonEvents Z T γ δ
  let xs := hammersleyOrderedUpdates E hE hties R
  apply hammersleySinkEvolve_property (fun x : ℝ => 0 < x)
  · intro x hx
    have hx' : x ∈ hammersleyPoissonSources Z δ ∩ Iic R := by simpa using hx
    exact hammersleyPoissonSources_subset_Ioi Z δ hx'.1
  · intro x hx
    change x ∈ hammersleySinkUpdates ((xs.map (fun p => hammersleyCoupledEventOfMark p.2)).filterMap
      HammersleyCoupledEvent.upper) at hx
    rw [hammersleyCoupledUpper_updates] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hp' := List.mem_filter.mp hp
    have hmarks : p.2 ≠ -2 ∧ p.2 ≠ -1 := of_decide_eq_true hp'.2
    have hpE := ((mem_hammersleyOrderedUpdates E hE hties R p).mp hp'.1).1
    obtain ⟨z, ⟨_, _, _, _⟩, rfl⟩ := hpE
    have h := hammersleyCoupledCloudMark_update δ hδ z hmarks.1 hmarks.2
    rw [h.2]
    exact h.1

/-- Ranked witnesses at increasing times are ordered when the original
cloud has distinct time and spatial coordinates. -/
theorem HammersleyCoupledRankWitness.time_le_of_distinct_coordinates
    {Z : Set Plane} {T₁ T₂ γ δ d₁ d₂ : ℝ} (hT : T₁ ≤ T₂) (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (htime : ∀ x ∈ Z, ∀ y ∈ Z, x 0 = y 0 → x = y)
    (hspace : ∀ x ∈ Z, ∀ y ∈ Z, x 1 = y 1 → x = y)
    (h₁ : HammersleyCoupledRankWitness Z T₁ γ δ
      (Z ∩ hammersleyRemovedSinkStrip γ δ T₁).encard.toNat d₁)
    (h₂ : HammersleyCoupledRankWitness Z T₂ γ δ
      (Z ∩ hammersleyRemovedSinkStrip γ δ T₂).encard.toNat d₂) : d₁ ≤ d₂ := by
  apply HammersleyCoupledRankWitness.time_le hT hγδ htime h₁ h₂
  intro R hB hE ht
  exact hammersleyCoupledUpper_updates_fresh Z T₂ γ δ R (hγ.trans_le hγδ) hspace hB hE ht

/-- Every ranked discrepancy witness is at a positive spatial location. -/
theorem HammersleyCoupledRankWitness.pos {Z : Set Plane} {T γ δ : ℝ} {k : ℕ} {d : ℝ}
    (hδ : 0 < δ) (h : HammersleyCoupledRankWitness Z T γ δ k d) : 0 < d := by
  obtain ⟨_, hB, hE, ht, R, _, _, hd, _⟩ := h
  exact hammersleyCoupledCloudUpper_pos Z T γ δ R hδ hB hE ht d (Finset.mem_sdiff.mp hd).1

/-- The removed-sink strip increases with its time cutoff. -/
theorem hammersleyRemovedSinkStrip_mono_time (γ δ T₁ T₂ : ℝ) (hT : T₁ ≤ T₂) :
    hammersleyRemovedSinkStrip γ δ T₁ ⊆ hammersleyRemovedSinkStrip γ δ T₂ := by
  intro z hz
  exact ⟨⟨hz.1.1, hz.1.2.trans hT⟩, hz.2⟩

/-- The count of removed sinks is almost surely nondecreasing in time. -/
theorem IsPoissonPointProcess.ae_removedSinkCount_mono_time
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Set Plane}
    (hZ : IsPoissonPointProcess P Z volume) (γ δ T₁ T₂ : ℝ) (hT : T₁ ≤ T₂) :
    ∀ᵐ ω ∂P, (Z ω ∩ hammersleyRemovedSinkStrip γ δ T₁).encard.toNat ≤
      (Z ω ∩ hammersleyRemovedSinkStrip γ δ T₂).encard.toNat := by
  have hB : MeasurableSet (hammersleyRemovedSinkStrip γ δ T₂) :=
    measurableSet_planarCoordinateSet measurableSet_Ioc measurableSet_Ioc
  have hfin : (volume : Measure Plane) (hammersleyRemovedSinkStrip γ δ T₂) < ∞ := by
    rw [hammersleyRemovedSinkStrip, volume_planarCoordinateSet_Ioc]
    finiteness
  filter_upwards [hZ.ae_finite_inter hB hfin] with ω hω
  have hsub := Set.inter_subset_inter_right (Z ω) (hammersleyRemovedSinkStrip_mono_time γ δ T₁ T₂ hT)
  exact ENat.toNat_le_toNat (Set.encard_le_encard hsub) (Set.encard_ne_top_iff.mpr hω)

end ParetoPeeling
