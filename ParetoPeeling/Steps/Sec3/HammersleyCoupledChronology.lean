import ParetoPeeling.Steps.Sec3.HammersleyCoupledEventEncoding

/-! # Chronology of coupled Hammersley events

Finite marked configurations and the coupled cloud produce the same
chronologically ordered event lists.
-/

open Set MeasureTheory ProbabilityTheory Filter
namespace ParetoPeeling

/-- A finite configuration of projected cloud points has the same sorted
list as the corresponding filtered cloud events. -/
theorem hammersleyChronologicalPointList_eq_orderedCloud
    (E : Set (ℝ × ℝ)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q)
    (L : ℝ) (pred : ℝ × ℝ → Bool) (f : ℝ × ℝ → Plane)
    (hf : ∀ p, (f p) 0 = p.1) (C : FinitePointConfiguration Plane)
    (hC : ((C.points : Finset Plane) : Set Plane) =
      f '' (E ∩ {p | p.2 ≤ L ∧ pred p = true})) :
    hammersleyChronologicalPointList (fun i : Fin C.points.card => C.planarPointAt i) =
      ((hammersleyOrderedUpdates E hE hties L).filter pred).map f := by
  have htime : ∀ x ∈ C.points, ∀ y ∈ C.points, x 0 = y 0 → x = y := by
    intro x hx y hy hxy
    have hx' : x ∈ ((C.points : Finset Plane) : Set Plane) := hx
    have hy' : y ∈ ((C.points : Finset Plane) : Set Plane) := hy
    rw [hC] at hx' hy'
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx'
    obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hy'
    have hpq : p = q := hties p hp q hq (by simpa only [hf] using hxy)
    rw [hpq]
  have hinj : Function.Injective (fun i : Fin C.points.card => (C.planarPointAt i) 0) := by
    intro i j hij
    apply C.planarPointAt_injective
    exact htime _ (C.planarPointAt_mem i.isLt) _ (C.planarPointAt_mem j.isLt) hij
  have hordered : (((hammersleyOrderedUpdates E hE hties L).filter pred).map f).Pairwise
      (fun x y => x 0 < y 0) := by
    rw [List.pairwise_map]
    apply ((pairwise_hammersleyOrderedUpdates E hE hties L).filter pred).imp
    intro p q hpq
    simpa only [hf] using hpq
  apply eq_of_pairwise_time_of_mem_iff (pairwise_hammersleyChronologicalPointList _ hinj) hordered
  intro z
  rw [mem_hammersleyChronologicalPointList, List.mem_map]
  have hex : (∃ i : Fin C.points.card, C.planarPointAt i = z) ↔ z ∈ C.points := by
    constructor
    · rintro ⟨i, rfl⟩
      exact C.planarPointAt_mem i.isLt
    · intro hz
      obtain ⟨i, hi, he⟩ := C.exists_planarPointAt z hz
      exact ⟨⟨i, hi⟩, he⟩
  rw [hex]
  change z ∈ ((C.points : Finset Plane) : Set Plane) ↔ _
  rw [hC]
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq, List.mem_filter,
    mem_hammersleyOrderedUpdates]
  tauto

/-- The lower coupled cutoff and the ordinary encoded strip have the same
particle evolution. -/
theorem hammersleyConfigurationChronologicalEvolve_eq_coupledLower
    (Z : Set Plane) (T L γ δ : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q)
    (A : FinitePointConfiguration ℝ) (C : FinitePointConfiguration Plane)
    (hC : ((C.points : Finset Plane) : Set Plane) =
      hammersleyEventPoint '' (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-γ⁻¹) L))) :
    (hammersleyConfigurationChronologicalEvolve A C).points =
      hammersleySinkEvolve A.points ((hammersleyCoupledCloudEvents
        (hammersleyCoupledPoissonEvents Z T γ δ) hE hties L).map HammersleyCoupledEvent.lower) := by
  have hC' : ((C.points : Finset Plane) : Set Plane) = hammersleyLowerEventPoint ''
      (hammersleyCoupledPoissonEvents Z T γ δ ∩ {p | p.2 ≤ L ∧ true = true}) := by
    rw [hC, hammersleyLowerEventPoint_image Z T L γ δ hδ hL]
    simp only [and_true]
  have hlist := hammersleyChronologicalPointList_eq_orderedCloud
    (hammersleyCoupledPoissonEvents Z T γ δ) hE hties L (fun _ => true) hammersleyLowerEventPoint
    (fun p => by simp [hammersleyLowerEventPoint]) C hC'
  simp only [List.filter_true] at hlist
  rw [hammersleyConfigurationChronologicalEvolve_points, hlist,
    hammersleyCoupledCloudEvents, hammersleyCoupledEvents_lower_eq]

/-- The upper coupled cutoff and the ordinary shared-sink strip have the
same particle evolution. -/
theorem hammersleyConfigurationChronologicalEvolve_eq_coupledUpper
    (Z : Set Plane) (T L γ δ : ℝ) (hγ : 0 < γ) (hγδ : γ ≤ δ) (hL : 0 ≤ L)
    (hE : HammersleyUpdatesLeftFinite (hammersleyCoupledPoissonEvents Z T γ δ))
    (hties : ∀ p ∈ hammersleyCoupledPoissonEvents Z T γ δ,
      ∀ q ∈ hammersleyCoupledPoissonEvents Z T γ δ, p.1 = q.1 → p = q)
    (A : FinitePointConfiguration ℝ) (C : FinitePointConfiguration Plane)
    (hC : ((C.points : Finset Plane) : Set Plane) =
      hammersleyEventPoint '' (Z ∩ planarCoordinateSet (Ioc 0 T) (Ioc (-δ⁻¹) L))) :
    (hammersleyConfigurationChronologicalEvolve A C).points =
      hammersleySinkEvolve A.points ((hammersleyCoupledCloudEvents
        (hammersleyCoupledPoissonEvents Z T γ δ) hE hties L).filterMap HammersleyCoupledEvent.upper) := by
  have hC' : ((C.points : Finset Plane) : Set Plane) = hammersleyUpperEventPoint ''
      (hammersleyCoupledPoissonEvents Z T γ δ ∩ {p | p.2 ≤ L ∧ decide (p.2 ≠ -2) = true}) := by
    rw [hC, hammersleyUpperEventPoint_image Z T L γ δ hγ hγδ hL]
    simp only [decide_eq_true_eq]
  have hlist := hammersleyChronologicalPointList_eq_orderedCloud
    (hammersleyCoupledPoissonEvents Z T γ δ) hE hties L (fun p => decide (p.2 ≠ -2))
    hammersleyUpperEventPoint (fun p => by simp [hammersleyUpperEventPoint]) C hC'
  rw [hammersleyConfigurationChronologicalEvolve_points, hlist,
    hammersleyCoupledCloudEvents, hammersleyCoupledEvents_upper_eq]

end ParetoPeeling
