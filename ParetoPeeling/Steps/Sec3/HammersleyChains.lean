import ParetoPeeling.Steps.Sec3.HammersleyWitness
import Mathlib.Order.Height

/-! # Ordered point chains and particle updates

Chains in a finite ordered list of planar points correspond to increasing
subsequences of their spatial coordinates.
-/

namespace ParetoPeeling

/-- Filtering a time-ordered list by a coordinatewise chain gives a strictly
increasing list of spatial coordinates when there are no spatial ties. -/
theorem pairwise_spatial_of_filtered_chain
    {α β : Type} [LinearOrder α] [LinearOrder β]
    (points : List (α × β)) (C : Finset (α × β))
    (htime : points.Pairwise (fun p q => p.1 < q.1))
    (hspatial : (points.map Prod.snd).Nodup)
    (hC : IsChain (fun p q : α × β => p.1 ≤ q.1 ∧ p.2 ≤ q.2) (C : Set (α × β))) :
    ((points.filter (fun p => decide (p ∈ C))).map Prod.snd).Pairwise (· < ·) := by
  classical
  let L := points.filter (fun p => decide (p ∈ C))
  have hLsub : L.Sublist points := List.filter_sublist
  have htimeL : L.Pairwise (fun p q => p.1 < q.1) := htime.sublist hLsub
  have hnodup : points.Nodup := hspatial.of_map Prod.snd
  have hinj := (List.nodup_map_iff_inj_on hnodup).mp hspatial
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_forall_sublist.mpr
  intro p q hpq
  have hp : p ∈ L := hpq.subset (by simp)
  have hq : q ∈ L := hpq.subset (by simp)
  have hpC : p ∈ C := ((by simpa [L] using hp) : p ∈ points ∧ p ∈ C).2
  have hqC : q ∈ C := ((by simpa [L] using hq) : q ∈ points ∧ q ∈ C).2
  have hpP : p ∈ points := hLsub.subset hp
  have hqP : q ∈ points := hLsub.subset hq
  have ht : p.1 < q.1 := List.pairwise_iff_forall_sublist.mp htimeL hpq
  have hpqne : p ≠ q := fun h => (ne_of_lt ht) (congrArg Prod.fst h)
  have hsecondne : p.2 ≠ q.2 := fun h => hpqne (hinj p hpP q hqP h)
  rcases hC hpC hqC hpqne with hpq | hqp
  · exact lt_of_le_of_ne hpq.2 hsecondne
  · exact ((not_le_of_gt ht) hqp.1).elim

/-- A coordinatewise chain in a time-ordered configuration has at most as
many points as the final Hammersley particle count. -/
theorem finset_chain_card_le_hammersleyEvolve
    {α β : Type} [LinearOrder α] [LinearOrder β] [NoMinOrder β]
    (points : List (α × β)) (C : Finset (α × β))
    (htime : points.Pairwise (fun p q => p.1 < q.1))
    (hspatial : (points.map Prod.snd).Nodup)
    (hCsub : ∀ p ∈ C, p ∈ points)
    (hC : IsChain (fun p q : α × β => p.1 ≤ q.1 ∧ p.2 ≤ q.2) (C : Set (α × β))) :
    C.card ≤ (hammersleyEvolve ∅ (points.map Prod.snd)).card := by
  classical
  let L := points.filter (fun p => decide (p ∈ C))
  have hLsub : L.Sublist points := List.filter_sublist
  have hLnodup : L.Nodup := (hspatial.of_map Prod.snd).sublist hLsub
  have hto : L.toFinset = C := by
    ext p
    simp only [List.mem_toFinset, L, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hp
      exact ⟨hCsub p hp, hp⟩
  have hlen : L.length = C.card := by
    rw [← hto, List.toFinset_card_of_nodup hLnodup]
  have hinc := pairwise_spatial_of_filtered_chain points C htime hspatial hC
  have hbound := increasing_sublist_length_le_hammersleyEvolve_card
    (L.map Prod.snd) (points.map Prod.snd) (hLsub.map Prod.snd) hinc hspatial
  simpa only [List.length_map, hlen] using hbound

/-- The chain height of a time-ordered finite configuration is bounded by
the number of Hammersley particles. -/
theorem chainHeight_le_hammersleyEvolve_card
    {α β : Type} [LinearOrder α] [LinearOrder β] [NoMinOrder β]
    (points : List (α × β))
    (htime : points.Pairwise (fun p q => p.1 < q.1))
    (hspatial : (points.map Prod.snd).Nodup) :
    {p | p ∈ points}.chainHeight (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) ≤
      ((hammersleyEvolve ∅ (points.map Prod.snd)).card : ℕ∞) := by
  classical
  rw [Set.chainHeight_eq_iSup]
  apply iSup_le
  intro C
  have hfinite : C.val.Finite := (points.toFinset.finite_toSet).subset (by
    intro p hp
    exact List.mem_toFinset.mpr (C.property.1 hp))
  have hsub : ∀ p ∈ hfinite.toFinset, p ∈ points := by
    intro p hp
    exact C.property.1 (by simpa using hp)
  have hchain : IsChain (fun p q : α × β => p.1 ≤ q.1 ∧ p.2 ≤ q.2)
      (hfinite.toFinset : Set (α × β)) := by
    simpa only [Set.Finite.coe_toFinset] using C.property.2
  have hcard := finset_chain_card_le_hammersleyEvolve points hfinite.toFinset htime hspatial hsub hchain
  rw [hfinite.encard_eq_coe_toFinset_card]
  exact_mod_cast hcard

/-- A Hammersley particle configuration is witnessed by a coordinatewise
chain of the same size among the processed points. -/
theorem hammersleyEvolve_card_le_chainHeight
    {α β : Type} [LinearOrder α] [LinearOrder β] [NoMinOrder β]
    (points : List (α × β))
    (htime : points.Pairwise (fun p q => p.1 < q.1))
    (hspatial : (points.map Prod.snd).Nodup) :
    ((hammersleyEvolve ∅ (points.map Prod.snd)).card : ℕ∞) ≤
      {p | p ∈ points}.chainHeight (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) := by
  classical
  obtain ⟨vals, hsub, hinc, hlen, _⟩ :=
    hammersleyEvolve_card_is_longest_increasing_sublist (points.map Prod.snd) hspatial
  obtain ⟨L, hLsub, hmap⟩ := List.sublist_map_iff.mp hsub
  have htimeL := htime.sublist hLsub
  have hposL : L.Pairwise (fun p q => p.2 < q.2) := by
    apply List.pairwise_map.mp
    simpa only [hmap] using hinc
  let R (p q : α × β) : Prop :=
    (p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2)
  letI : Std.Symm R := ⟨fun _ _ h => h.symm⟩
  have hpair : L.Pairwise R := by
    apply List.pairwise_iff_forall_sublist.mpr
    intro p q hpq
    exact Or.inl ⟨(List.pairwise_iff_forall_sublist.mp htimeL hpq).le,
      (List.pairwise_iff_forall_sublist.mp hposL hpq).le⟩
  have hchain : IsChain (fun p q : α × β => p.1 ≤ q.1 ∧ p.2 ≤ q.2) {p | p ∈ L} := by
    exact hpair.set_pairwise
  have hfinite : {p | p ∈ L}.Finite := by
    simp
  have hto : hfinite.toFinset = L.toFinset := by
    ext p
    simp
  have hLnodup : L.Nodup := (hspatial.of_map Prod.snd).sublist hLsub
  have hcard : {p | p ∈ L}.encard = (L.length : ℕ∞) := by
    rw [hfinite.encard_eq_coe_toFinset_card, hto, List.toFinset_card_of_nodup hLnodup]
  have hbound := Set.encard_le_chainHeight_of_isChain {p | p ∈ points} {p | p ∈ L}
    (fun _ hp => hLsub.subset hp) hchain
  rw [hcard] at hbound
  have hl : L.length = (hammersleyEvolve ∅ (points.map Prod.snd)).card := by
    simpa only [hmap, List.length_map] using hlen
  simpa only [hl] using hbound

/-- The height of a finite time-ordered configuration equals its Hammersley
particle count when spatial coordinates are distinct. -/
theorem chainHeight_eq_hammersleyEvolve_card
    {α β : Type} [LinearOrder α] [LinearOrder β] [NoMinOrder β]
    (points : List (α × β))
    (htime : points.Pairwise (fun p q => p.1 < q.1))
    (hspatial : (points.map Prod.snd).Nodup) :
    {p | p ∈ points}.chainHeight (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2) =
      ((hammersleyEvolve ∅ (points.map Prod.snd)).card : ℕ∞) :=
  le_antisymm (chainHeight_le_hammersleyEvolve_card points htime hspatial)
    (hammersleyEvolve_card_le_chainHeight points htime hspatial)

end ParetoPeeling
