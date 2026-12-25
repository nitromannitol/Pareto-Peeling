import ParetoPeeling.Steps.Sec3.HammersleySpaceTime
import ParetoPeeling.Steps.Sec3.HammersleyFlux

/-! # Flux for locally finite particle evolutions

The finite-cutoff particle flux counts the increase of particles below that
cutoff under a locally finite space-time cloud.
-/

namespace ParetoPeeling

/-- Flux through a cutoff for a locally finite space-time cloud. -/
noncomputable def hammersleyCloudFlux {α β : Type} [LinearOrder α] [LinearOrder β]
    (A : Set β) (hA : HammersleyLeftFinite A) (E : Set (α × β))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : β) : ℕ :=
  hammersleyFlux (hA r).toFinset ((hammersleyOrderedUpdates E hE hties r).map Prod.snd) r

/-- For a cloud with distinct, fresh spatial updates, the cutoff flux equals
the increase in the number of particles below the cutoff. -/
theorem card_hammersleyCloudTruncated_eq_add_flux {α β : Type} [LinearOrder α] [LinearOrder β]
    (A : Set β) (hA : HammersleyLeftFinite A) (E : Set (α × β))
    (hE : HammersleyUpdatesLeftFinite E)
    (hties : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) (r : β)
    (hspace : ∀ p ∈ E, ∀ q ∈ E, p.2 = q.2 → p = q)
    (hfresh : ∀ p ∈ E, p.2 ∉ A) :
    (hammersleyCloudTruncated A hA E hE hties r).card =
      (hA r).toFinset.card + hammersleyCloudFlux A hA E hE hties r := by
  classical
  let L := hammersleyOrderedUpdates E hE hties r
  have ht : L.Pairwise (fun p q => p.1 < q.1) := pairwise_hammersleyOrderedUpdates E hE hties r
  have hn : L.Nodup := ht.imp (fun hpq he => (ne_of_lt hpq) (congrArg Prod.fst he))
  have hn' : (L.map Prod.snd).Nodup := by
    apply (List.nodup_map_iff_inj_on hn).mpr
    intro p hp q hq he
    exact hspace p ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
      q ((mem_hammersleyOrderedUpdates E hE hties r q).mp hq).1 he
  have hf : ∀ y ∈ L.map Prod.snd, y ∉ (hA r).toFinset := by
    intro y hy hyA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have hpE := ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
    have hpA : p.2 ∈ A ∩ Set.Iic r := by simpa using hyA
    exact hfresh p hpE hpA.1
  have hinit : ((hA r).toFinset.filter (fun y => y ≤ r)) = (hA r).toFinset := by
    apply Finset.filter_eq_self.mpr
    intro y hy
    have hy' : y ∈ A ∩ Set.Iic r := by simpa using hy
    exact hy'.2
  have hbound : ∀ y ∈ hammersleyCloudTruncated A hA E hE hties r, y ≤ r := by
    apply hammersleyEvolve_le_of_bound
    · intro y hy
      have hy' : y ∈ A ∩ Set.Iic r := by simpa using hy
      exact hy'.2
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).2
  have hfinal : (hammersleyCloudTruncated A hA E hE hties r).filter (fun y => y ≤ r) =
      hammersleyCloudTruncated A hA E hE hties r := Finset.filter_eq_self.mpr hbound
  have h := card_hammersleyEvolve_filter_le_eq_add_flux (hA r).toFinset (L.map Prod.snd) r hn' hf
  change ((hammersleyCloudTruncated A hA E hE hties r).filter (fun y => y ≤ r)).card =
    ((hA r).toFinset.filter (fun y => y ≤ r)).card + hammersleyCloudFlux A hA E hE hties r at h
  rw [hfinal, hinit] at h
  exact h

end ParetoPeeling
