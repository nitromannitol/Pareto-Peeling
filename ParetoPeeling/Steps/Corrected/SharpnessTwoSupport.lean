import ParetoPeeling.Steps.Corrected.SharpnessHullComparison

/-! # Sampled two-support induction

The two chains in the sharpness construction concatenate into a strict
northeast chain. Two sampled points in the other quadrants support its layers.
-/

open Set

namespace ParetoPeeling

open Prop43Refutation (openUL openUR openLL openLR)

/-- Four sampled quadrant witnesses of level `k` force level `k + 1`. -/
theorem sharpness_succ_le_height (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) {x : Plane} {k : ℕ}
    (hUL : ∃ a ∈ A ∩ openUL x, (k : ℕ∞) ≤ height ψ A a)
    (hUR : ∃ a ∈ A ∩ openUR x, (k : ℕ∞) ≤ height ψ A a)
    (hLL : ∃ a ∈ A ∩ openLL x, (k : ℕ∞) ≤ height ψ A a)
    (hLR : ∃ a ∈ A ∩ openLR x, (k : ℕ∞) ≤ height ψ A a) :
    ((k + 1 : ℕ) : ℕ∞) ≤ height ψ A x := by
  have conv : ∀ q : Set Plane, (∃ a ∈ A ∩ q, (k : ℕ∞) ≤ height ψ A a) →
      (A ∩ interior (peel ψ A k) ∩ q).Nonempty := by
    rintro q ⟨a, ⟨ha, haq⟩, hk⟩
    have hmem : a ∈ interior (peel ψ A k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · exact (mem_interior_peel_iff_le_height A a hkpos).2 hk
    exact ⟨a, ⟨ha, hmem⟩, haq⟩
  have hx : x ∈ interior (peel ψ A (k + 1)) := by
    rw [peel_succ]
    exact sharpness_four_quadrants ψ p hp hflat hfacet _ (hA.subset inter_subset_left) x
      (conv _ hUL) (conv _ hUR) (conv _ hLL) (conv _ hLR)
  exact (mem_interior_peel_iff_le_height A x (by omega)).1 hx

/-- Interior points of a sampled chain survive as long as they have the required
number of neighbors on each side and both sampled supports remain available. -/
theorem sharpness_chain_support_induction (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) (a : ℕ → Plane) (N M : ℕ) (bUL bLR : Plane)
    (ha : ∀ i < N, a i ∈ A)
    (hchain : ∀ i j, i < j → j < N → a j ∈ openUR (a i))
    (hbUL : bUL ∈ A) (hbLR : bLR ∈ A)
    (hUL : ∀ i < N, bUL ∈ openUL (a i)) (hLR : ∀ i < N, bLR ∈ openLR (a i))
    (hULh : (M : ℕ∞) ≤ height ψ A bUL) (hLRh : (M : ℕ∞) ≤ height ψ A bLR) :
    ∀ k ≤ M, ∀ i, k ≤ i → i + k < N → (k : ℕ∞) ≤ height ψ A (a i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk i hki hiN
    have hi : i < N := by omega
    have hpN : i + 1 < N := by omega
    have hmN : i - 1 < N := by omega
    have hm : (k : ℕ∞) ≤ height ψ A (a (i - 1)) := ih (by omega) _ (by omega) (by omega)
    have hp' : (k : ℕ∞) ≤ height ψ A (a (i + 1)) := ih (by omega) _ (by omega) (by omega)
    have hkM : (k : ℕ∞) ≤ (M : ℕ∞) := by exact_mod_cast (show k ≤ M by omega)
    have hprev := hchain (i - 1) i (by omega) hi
    have hnext := hchain i (i + 1) (by omega) hpN
    apply sharpness_succ_le_height ψ p hp hflat hfacet hA
    · exact ⟨bUL, ⟨hbUL, hUL i hi⟩, hkM.trans hULh⟩
    · exact ⟨a (i + 1), ⟨ha _ hpN, hnext⟩, hp'⟩
    · exact ⟨a (i - 1), ⟨ha _ hmN, ⟨hprev.1, hprev.2⟩⟩, hm⟩
    · exact ⟨bLR, ⟨hbLR, hLR i hi⟩, hkM.trans hLRh⟩

/-- The two-support lower bound at a query between two sampled strict chains.
The supports are sampled points; a support height of `min t (N - t)` suffices. -/
theorem sharpness_two_support_lower (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) (a : ℕ → Plane) (N M t : ℕ) (x bUL bLR : Plane)
    (ht : 0 < t) (htN : t < N) (hM : min t (N - t) ≤ M)
    (ha : ∀ i < N, a i ∈ A)
    (hchain : ∀ i j, i < j → j < N → a j ∈ openUR (a i))
    (hbUL : bUL ∈ A) (hbLR : bLR ∈ A)
    (hUL : ∀ i < N, bUL ∈ openUL (a i)) (hLR : ∀ i < N, bLR ∈ openLR (a i))
    (hULh : (M : ℕ∞) ≤ height ψ A bUL) (hLRh : (M : ℕ∞) ≤ height ψ A bLR)
    (hxUL : bUL ∈ openUL x) (hxLR : bLR ∈ openLR x)
    (hxLL : a (t - 1) ∈ openLL x) (hxUR : a t ∈ openUR x) :
    ((min t (N - t) : ℕ) : ℕ∞) ≤ height ψ A x := by
  let K := min t (N - t)
  have hKt : K ≤ t := min_le_left _ _
  have hKN : K ≤ N - t := min_le_right _ _
  have hKpos : 0 < K := lt_min ht (by omega)
  have hKM : K ≤ M := hM
  have hleft : ((K - 1 : ℕ) : ℕ∞) ≤ height ψ A (a (t - 1)) :=
    sharpness_chain_support_induction ψ p hp hflat hfacet hA a N M bUL bLR
      ha hchain hbUL hbLR hUL hLR hULh hLRh (K - 1) (by omega) (t - 1) (by omega) (by omega)
  have hright : ((K - 1 : ℕ) : ℕ∞) ≤ height ψ A (a t) :=
    sharpness_chain_support_induction ψ p hp hflat hfacet hA a N M bUL bLR
      ha hchain hbUL hbLR hUL hLR hULh hLRh (K - 1) (by omega) t (by omega) (by omega)
  have hsupport : ((K - 1 : ℕ) : ℕ∞) ≤ (M : ℕ∞) := by
    exact_mod_cast (show K - 1 ≤ M by omega)
  have hout := sharpness_succ_le_height ψ p hp hflat hfacet hA
    ⟨bUL, ⟨hbUL, hxUL⟩, hsupport.trans hULh⟩
    ⟨a t, ⟨ha t htN, hxUR⟩, hright⟩
    ⟨a (t - 1), ⟨ha (t - 1) (by omega), hxLL⟩, hleft⟩
    ⟨bLR, ⟨hbLR, hxLR⟩, hsupport.trans hLRh⟩
  have heq : K - 1 + 1 = K := by omega
  simpa only [heq] using hout

end ParetoPeeling
