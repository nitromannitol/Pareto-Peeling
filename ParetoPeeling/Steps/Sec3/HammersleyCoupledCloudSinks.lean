import ParetoPeeling.Steps.Sec3.HammersleyCouplingStripLaws
import ParetoPeeling.Steps.Sec3.HammersleyCoupledSpaceTime

/-! # Removed sinks in the common event cloud

The lower-only sink events in a chronological cloud are exactly the points
of the removed-sink strip.
-/

open Set
namespace ParetoPeeling

/-- Counting lower-only sink events is filtering their `-2` spatial marks. -/
theorem hammersleyRemovedSinkCount_map_marks {α : Type} (events : List (α × ℝ)) :
    hammersleyRemovedSinkCount (events.map (fun p => hammersleyCoupledEventOfMark p.2)) =
      (events.filter (fun p => decide (p.2 = -2))).length := by
  induction events with
  | nil => rfl
  | cons p es ih =>
    simp only [hammersleyCoupledEventOfMark] at ih
    by_cases hp : p.2 = -2
    · simp [hammersleyCoupledEventOfMark, hammersleyRemovedSinkCount, hp, ih, Nat.add_comm]
    · by_cases hp' : p.2 = -1 <;>
      simp [hammersleyCoupledEventOfMark, hammersleyRemovedSinkCount, hp, hp', ih]

/-- Under positive `δ`, the lower-only mark corresponds exactly to the
removed-sink side of the spatial strip. -/
theorem hammersleyCoupledCloudMark_eq_removed (δ : ℝ) (z : Plane) :
    (hammersleyCoupledCloudMark δ z).2 = -2 ↔ z 1 ≤ -(1 / δ) := by
  change (if z 1 ≤ -(1 / δ) then (-2 : ℝ) else if z 1 ≤ 0 then -1 else z 1) = -2 ↔ _
  by_cases h : z 1 ≤ -(1 / δ)
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    by_cases hz : z 1 ≤ 0
    · rw [if_pos hz]
      constructor
      · intro he
        norm_num at he
      · intro hc
        exact (h hc).elim
    · rw [if_neg hz]
      have hne : z 1 ≠ -2 := by linarith
      exact ⟨fun he => (hne he).elim, fun hc => (h hc).elim⟩

/-- At any nonnegative cutoff, the number of lower-only events equals the
number of original cloud points in the removed-sink strip. -/
theorem hammersleyCoupledCloud_removedSinkCount
    (Z : Set Plane) (T γ δ r : ℝ) (hr : 0 ≤ r)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 0 = y 0 → x = y)
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q) :
    hammersleyRemovedSinkCount (hammersleyCoupledCloudEvents
      (hammersleyCoupledPoissonEvents Z T γ δ) hE hties r) =
    (Z ∩ hammersleyRemovedSinkStrip γ δ T).encard.toNat := by
  classical
  let E := hammersleyCoupledPoissonEvents Z T γ δ
  let L := hammersleyOrderedUpdates E hE hties r
  let R := L.filter (fun p => decide (p.2 = -2))
  have hnodup : R.Nodup := by
    have hpair := pairwise_hammersleyOrderedUpdates E hE hties r
    have hL : L.Nodup := hpair.imp (fun hpq he => (ne_of_lt hpq) (congrArg Prod.fst he))
    exact hL.filter _
  have hset : {p | p ∈ R} = hammersleyCoupledCloudMark δ ''
      (Z ∩ hammersleyRemovedSinkStrip γ δ T) := by
    ext p
    simp only [Set.mem_setOf_eq, R, List.mem_filter, decide_eq_true_eq, L,
      mem_hammersleyOrderedUpdates, E, hammersleyCoupledPoissonEvents, Set.mem_image,
      Set.mem_inter_iff, hammersleyRemovedSinkStrip, planarCoordinateSet, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨z, ⟨hz, hz0, hzT, hzlo⟩, rfl⟩, hzr⟩, hmark⟩
      refine ⟨z, ⟨hz, ⟨hz0, hzT⟩, hzlo, ?_⟩, rfl⟩
      exact (hammersleyCoupledCloudMark_eq_removed δ z).mp hmark
    · rintro ⟨z, ⟨hz, ⟨hz0, hzT⟩, hzlo, hzhi⟩, rfl⟩
      have hmark := (hammersleyCoupledCloudMark_eq_removed δ z).mpr hzhi
      refine ⟨⟨⟨z, ⟨hz, hz0, hzT, hzlo⟩, rfl⟩, ?_⟩, hmark⟩
      rw [hmark]
      linarith
  have hinj : Set.InjOn (hammersleyCoupledCloudMark δ) (Z ∩ hammersleyRemovedSinkStrip γ δ T) := by
    intro x hx y hy hxy
    apply hcoord x hx.1 y hy.1
    exact congrArg Prod.fst hxy
  have hlen : ({p | p ∈ R} : Set (ℝ × ℝ)).encard = (R.length : ℕ∞) := by
    have hfinite : ({p | p ∈ R} : Set (ℝ × ℝ)).Finite := R.toFinset.finite_toSet.subset (by simp)
    have hto : hfinite.toFinset = R.toFinset := by ext p; simp
    rw [hfinite.encard_eq_coe_toFinset_card, hto, List.toFinset_card_of_nodup hnodup]
  have henc : ({p | p ∈ R} : Set (ℝ × ℝ)).encard =
      (Z ∩ hammersleyRemovedSinkStrip γ δ T).encard := by
    rw [hset, hinj.encard_image]
  have hlen' := congrArg ENat.toNat (hlen.symm.trans henc)
  simpa only [ENat.toNat_coe, R, L, E, hammersleyCoupledCloudEvents,
    hammersleyRemovedSinkCount_map_marks] using hlen'

end ParetoPeeling
