import ParetoPeeling.Steps.Sec3.HammersleyEventStripCount

/-! # Freshness of an isolated boundary particle

The original source points, the origin, and ordinary updates have distinct
locations in a planar cloud with distinct spatial coordinates.
-/

open Set
namespace ParetoPeeling

/-- Both coupled projections have the same ordinary update locations. -/
theorem hammersleyCoupledEvents_updates_eq (events : List (HammersleyCoupledEvent ℝ)) :
    hammersleySinkUpdates (events.map HammersleyCoupledEvent.lower) =
      hammersleySinkUpdates (events.filterMap HammersleyCoupledEvent.upper) := by
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;>
    simp only [List.map_cons, List.filterMap_cons, HammersleyCoupledEvent.lower,
      HammersleyCoupledEvent.upper, hammersleySinkUpdates, ih]

/-- Coupled planar updates have distinct positive locations disjoint from
the source particles. -/
theorem hammersleyCoupledUpdates_distinct_pos
    (Z : Set Plane) (T γ δ R : ℝ) (hδ : 0 < δ)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 1 = y 1 → x = y)
    (hB : HammersleyLeftFinite (hammersleyPoissonSources Z δ))
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q) :
    let events := hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R
    let updates := hammersleySinkUpdates (events.map HammersleyCoupledEvent.lower)
    updates.Nodup ∧ (∀ x ∈ updates, x ∉ (hB R).toFinset) ∧ (∀ x ∈ updates, 0 < x) := by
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
    obtain ⟨w, ⟨hw, _, hwtime, _⟩, hwx⟩ := hsrc''.1
    have hzw : z = w := hcoord z hz w hw (hzx.trans hwx.symm)
    have heq := congrArg (fun p : Plane => p 0) hzw
    linarith
  have hpos : ∀ x ∈ ys.map Prod.snd, 0 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, _, hzpos, _, hzx⟩ := hrep p hp
    rw [← hzx]
    exact hzpos
  simpa only [hammersleyCoupledCloudEvents, hammersleyCoupledEvents_updates_eq,
    hammersleyCoupledUpper_updates] using (show (ys.map Prod.snd).Nodup ∧
      (∀ x ∈ ys.map Prod.snd, x ∉ (hB R).toFinset) ∧
      (∀ x ∈ ys.map Prod.snd, 0 < x) from ⟨hnd, hinit, hpos⟩)

/-- Adding the origin to the lower source configuration preserves freshness
of its coupled update list. -/
theorem hammersleyCoupledLower_origin_fresh
    (Z : Set Plane) (T γ δ R : ℝ) (hγδ : γ ≤ δ) (hδ : 0 < δ)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, x 1 = y 1 → x = y)
    (hA : HammersleyLeftFinite (hammersleyPoissonSources Z γ))
    (hB : HammersleyLeftFinite (hammersleyPoissonSources Z δ))
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q) :
    HammersleySinkEventsFresh (insert 0 (hA R).toFinset)
      ((hammersleyCoupledCloudEvents (hammersleyCoupledPoissonEvents Z T γ δ) hE hties R).map
        HammersleyCoupledEvent.lower) := by
  classical
  obtain ⟨hnd, havoid, hpos⟩ := hammersleyCoupledUpdates_distinct_pos Z T γ δ R hδ hcoord hB hE hties
  apply hammersleySinkEventsFresh_of_nodup _ _ hnd
  intro x hx hmem
  rcases Finset.mem_insert.mp hmem with h0 | hxA
  · have hp := hpos x hx
    linarith
  · have hxA' : x ∈ hammersleyPoissonSources Z γ ∩ Iic R := by simpa using hxA
    have hxB : x ∈ (hB R).toFinset := by
      simpa using (show x ∈ hammersleyPoissonSources Z δ ∩ Iic R from
        ⟨hammersleyPoissonSources_mono Z hγδ hxA'.1, hxA'.2⟩)
    exact havoid x hx hxB

end ParetoPeeling
