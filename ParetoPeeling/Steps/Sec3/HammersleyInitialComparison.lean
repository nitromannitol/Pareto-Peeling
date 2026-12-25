import ParetoPeeling.Steps.Sec3.HammersleyPoissonCloud
import ParetoPeeling.Steps.Sec3.HammersleyBoundary

/-! # Comparing particle initial conditions

The particle count started from a left-finite boundary dominates the
empty-start chain length, and the difference is bounded by the initial count.
-/

namespace ParetoPeeling

/-- A fresh left-finite initial particle set changes a rectangular chain
length by at most its number of particles below the cutoff. -/
theorem longestChain_rect_particle_comparison
    (Z : Set Plane) (T r : ℝ) (A : Set ℝ) (hA : HammersleyLeftFinite A)
    (hcoord : ∀ x ∈ Z, ∀ y ∈ Z, (x 0 = y 0 ∨ x 1 = y 1) → x = y)
    (hfresh : ∀ x ∈ Z, x 1 ∉ A)
    (hE : HammersleyUpdatesLeftFinite (hammersleyPoissonUpdates Z T))
    (hties : ∀ p ∈ hammersleyPoissonUpdates Z T,
      ∀ q ∈ hammersleyPoissonUpdates Z T, p.1 = q.1 → p = q) :
    (longestChain (Z ∩ rect 0 (pt T r))).toNat ≤
        (hammersleyCloudTruncated A hA (hammersleyPoissonUpdates Z T) hE hties r).card ∧
      (hammersleyCloudTruncated A hA (hammersleyPoissonUpdates Z T) hE hties r).card ≤
        (longestChain (Z ∩ rect 0 (pt T r))).toNat + (hA r).toFinset.card := by
  classical
  let h0 : HammersleyLeftFinite (∅ : Set ℝ) := fun _ => by simp
  let E := hammersleyPoissonUpdates Z T
  let L := hammersleyOrderedUpdates E hE hties r
  have ht : L.Pairwise (fun p q => p.1 < q.1) := pairwise_hammersleyOrderedUpdates E hE hties r
  have hnodup : L.Nodup := ht.imp (fun hpq he => (ne_of_lt hpq) (congrArg Prod.fst he))
  have hs : (L.map Prod.snd).Nodup := by
    apply (List.nodup_map_iff_inj_on hnodup).mpr
    intro p hp q hq he
    have hpE : p ∈ E := ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
    have hqE : q ∈ E := ((mem_hammersleyOrderedUpdates E hE hties r q).mp hq).1
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hpE
    obtain ⟨y, ⟨hy, _⟩, rfl⟩ := hqE
    rw [hcoord x hx y hy (Or.inr he)]
  have hf : ∀ y ∈ L.map Prod.snd, y ∉ (hA r).toFinset := by
    intro y hy hyA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have hpE : p ∈ E := ((mem_hammersleyOrderedUpdates E hE hties r p).mp hp).1
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hpE
    have hxA : (planarOrderEmbedding x).2 ∈ A ∩ Set.Iic r := by simpa using hyA
    exact hfresh x hx hxA.1
  have heq := longestChain_rect_eq_hammersleyCloudTruncated Z T r h0 hcoord hE hties
  have hzero : (h0 r).toFinset = ∅ := by ext x; simp
  have heq' : (longestChain (Z ∩ rect 0 (pt T r))).toNat =
      (hammersleyEvolve ∅ (L.map Prod.snd)).card := by
    have h := congrArg ENat.toNat heq
    simpa only [hammersleyCloudTruncated, hzero, ENat.toNat_coe, L, E] using h
  rw [heq']
  exact ⟨hammersleyEvolve_empty_card_le _ _, hammersleyEvolve_card_le_empty_add _ _ hs hf⟩

end ParetoPeeling
