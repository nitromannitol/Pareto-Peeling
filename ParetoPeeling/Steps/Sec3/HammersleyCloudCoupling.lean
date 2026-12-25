import ParetoPeeling.Steps.Sec3.HammersleySpaceTime
import ParetoPeeling.Steps.Sec3.HammersleyBoundary

/-! # Coupling particle evolutions

Coupled evolutions preserve inclusion and control the excess particle count
on every left ray.
-/

namespace ParetoPeeling

/-- Coupled space-time evolutions preserve inclusion of initial particle sets. -/
theorem hammersleyCloudEvolve_mono {α β : Type} [LinearOrder α] [LinearOrder β]
    {A B : Set β} (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B)
    (hAB : A ⊆ B) (E : Set (α × β)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) :
    hammersleyCloudEvolve A hA E hE hties ⊆ hammersleyCloudEvolve B hB E hE hties := by
  classical
  intro x hx
  change x ∈ hammersleyCloudTruncated A hA E hE hties x at hx
  change x ∈ hammersleyCloudTruncated B hB E hE hties x
  apply hammersleyEvolve_mono (points := (hammersleyOrderedUpdates E hE hties x).map Prod.snd) ?_ hx
  intro y hy
  have hy' : y ∈ A ∩ Set.Iic x := by simpa using hy
  have : y ∈ B ∩ Set.Iic x := ⟨hAB hy'.1, hy'.2⟩
  simpa using this

/-- On a left ray, the excess count in coupled evolutions is at most its
initial value when updates are distinct and fresh. -/
theorem hammersleyCloudTruncated_card_gap_le {α β : Type} [LinearOrder α] [LinearOrder β]
    {A B : Set β} (hA : HammersleyLeftFinite A) (hB : HammersleyLeftFinite B)
    (hAB : A ⊆ B) (E : Set (α × β)) (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : β)
    (hspace : ∀ p ∈ E, ∀ q ∈ E, p.2 = q.2 → p = q)
    (hfresh : ∀ p ∈ E, p.2 ∉ B) :
    (hammersleyCloudTruncated B hB E hE hties r).card -
      (hammersleyCloudTruncated A hA E hE hties r).card ≤
        (hB r).toFinset.card - (hA r).toFinset.card := by
  classical
  let L := hammersleyOrderedUpdates E hE hties r
  have ht : L.Pairwise (fun p q => p.1 < q.1) := pairwise_hammersleyOrderedUpdates E hE hties r
  have hnd : L.Nodup := ht.imp (fun hpq he => (ne_of_lt hpq) (congrArg Prod.fst he))
  have hnd' : (L.map Prod.snd).Nodup := by
    apply (List.nodup_map_iff_inj_on hnd).mpr
    intro p hp q hq he
    exact hspace p ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
      q ((mem_hammersleyOrderedUpdates E hE hties r q).mp hq).1 he
  have hsub : (hA r).toFinset ⊆ (hB r).toFinset := by
    intro y hy
    have hy' : y ∈ A ∩ Set.Iic r := by simpa using hy
    have : y ∈ B ∩ Set.Iic r := ⟨hAB hy'.1, hy'.2⟩
    simpa using this
  have hf : ∀ y ∈ L.map Prod.snd, y ∉ (hB r).toFinset := by
    intro y hy hyB
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have hpE := ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
    have hpB : p.2 ∈ B ∩ Set.Iic r := by simpa using hyB
    exact hfresh p hpE hpB.1
  exact hammersleyEvolve_card_gap_le hsub (L.map Prod.snd) hnd' hf

end ParetoPeeling
