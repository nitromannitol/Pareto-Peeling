import ParetoPeeling.Steps.Corrected.SharpnessTwoSupport
import ParetoPeeling.Steps.Sec4.Prop41

/-! # Strict quadrant witnesses and chains

The cone-cover theorem supplies strict witnesses even for an arbitrary query
point, including one lying on a cloud coordinate line.
-/

open Set

namespace ParetoPeeling

open Prop43Refutation (openUR openLL)

/-- A positive peeling level supplies a sampled southwest witness one level lower. -/
theorem sharpness_southwest_witness (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) {x : Plane} {k : ℕ}
    (hx : ((k + 1 : ℕ) : ℕ∞) ≤ height ψ A x) :
    ∃ a ∈ A ∩ openLL x, (k : ℕ∞) ≤ height ψ A a := by
  have hx' := (mem_interior_peel_iff_le_height A x (show 1 ≤ k + 1 by omega)).2 hx
  obtain ⟨a, ⟨ha, hak⟩, hcone⟩ := prop41ConeCoverStep_of_thm21 thm21 ψ A hA p hp k x hx'
  rw [hflat] at hcone
  simp only [Set.mem_setOf_eq, PiLp.sub_apply, sub_pos] at hcone
  refine ⟨a, ⟨ha, hcone⟩, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (mem_interior_peel_iff_le_height A a hk).1 hak

/-- A positive peeling level supplies a sampled northeast witness one level lower. -/
theorem sharpness_northeast_witness (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) {x : Plane} {k : ℕ}
    (hx : ((k + 1 : ℕ) : ℕ∞) ≤ height ψ A x) :
    ∃ a ∈ A ∩ openUR x, (k : ℕ∞) ≤ height ψ A a := by
  have hx' := (mem_interior_peel_iff_le_height A x (show 1 ≤ k + 1 by omega)).2 hx
  obtain ⟨a, ⟨ha, hak⟩, hcone⟩ := prop41ConeCoverStep_of_thm21 thm21 ψ A hA (-p)
    (PlanarNorm.neg_mem_cornerSet_iff.2 hp) k x hx'
  rw [PlanarNorm.flatCone_neg] at hcone
  have hc := neg_mem_interior_of_mem_interior_neg hcone
  rw [hflat] at hc
  simp only [Set.mem_setOf_eq, PiLp.neg_apply, PiLp.sub_apply, neg_pos, sub_neg] at hc
  refine ⟨a, ⟨ha, hc⟩, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (mem_interior_peel_iff_le_height A a hk).1 hak

/-- A chain strictly ordered in both coordinate directions. -/
def IsStrictNortheastChain (C : Set Plane) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
    (a 0 < b 0 ∧ a 1 < b 1) ∨ (b 0 < a 0 ∧ b 1 < a 1)

/-- Every level is realized by a strict chain southwest of the query. -/
theorem sharpness_exists_southwest_chain (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) :
    ∀ (m : ℕ) (x : Plane), (m : ℕ∞) ≤ height ψ A x →
      ∃ C ⊆ A ∩ openLL x, IsStrictNortheastChain C ∧ C.Finite ∧ C.ncard = m := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨∅, empty_subset _, fun _ ha => False.elim ha, finite_empty, ncard_empty _⟩
  | succ m ih =>
    intro x hx
    obtain ⟨a, ⟨haA, haq⟩, hah⟩ := sharpness_southwest_witness ψ p hp hflat hA hx
    obtain ⟨C, hC, hch, hCf, hcard⟩ := ih a hah
    have hnot : a ∉ C := fun h => lt_irrefl _ (hC h).2.1
    refine ⟨insert a C, ?_, ?_, hCf.insert a, ?_⟩
    · intro z hz
      rcases hz with rfl | hz
      · exact ⟨haA, haq⟩
      · exact ⟨(hC hz).1, Prop43Refutation.openLL_trans haq (hC hz).2⟩
    · intro s hs t ht hst
      rcases hs with rfl | hs <;> rcases ht with rfl | ht
      · exact absurd rfl hst
      · exact Or.inr ⟨(hC ht).2.1, (hC ht).2.2⟩
      · exact Or.inl ⟨(hC hs).2.1, (hC hs).2.2⟩
      · exact hch s hs t ht hst
    · rw [Set.ncard_insert_of_notMem hnot hCf, hcard]

/-- Every level is also realized by a strict chain northeast of the query. -/
theorem sharpness_exists_northeast_chain (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) :
    ∀ (m : ℕ) (x : Plane), (m : ℕ∞) ≤ height ψ A x →
      ∃ C ⊆ A ∩ openUR x, IsStrictNortheastChain C ∧ C.Finite ∧ C.ncard = m := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨∅, empty_subset _, fun _ ha => False.elim ha, finite_empty, ncard_empty _⟩
  | succ m ih =>
    intro x hx
    obtain ⟨a, ⟨haA, haq⟩, hah⟩ := sharpness_northeast_witness ψ p hp hflat hA hx
    obtain ⟨C, hC, hch, hCf, hcard⟩ := ih a hah
    have hnot : a ∉ C := fun h => lt_irrefl _ (hC h).2.1
    refine ⟨insert a C, ?_, ?_, hCf.insert a, ?_⟩
    · intro z hz
      rcases hz with rfl | hz
      · exact ⟨haA, haq⟩
      · exact ⟨(hC hz).1, Prop43Refutation.openUR_trans haq (hC hz).2⟩
    · intro s hs t ht hst
      rcases hs with rfl | hs <;> rcases ht with rfl | ht
      · exact absurd rfl hst
      · exact Or.inl ⟨(hC ht).2.1, (hC ht).2.2⟩
      · exact Or.inr ⟨(hC hs).2.1, (hC hs).2.2⟩
      · exact hch s hs t ht hst
    · rw [Set.ncard_insert_of_notMem hnot hCf, hcard]

/-- Longest chain for the strict coordinate order, including the empty chain. -/
noncomputable def strictNortheastLongestChain (A : Set Plane) : ℕ∞ :=
  ⨆ (C : Set Plane) (_ : C ⊆ A) (_ : IsStrictNortheastChain C), C.encard

/-- Strict-chain length is dominated by the componentwise longest-chain length. -/
theorem sharpness_strict_chain_le_longestChain (A : Set Plane) :
    strictNortheastLongestChain A ≤ longestChain A := by
  unfold strictNortheastLongestChain longestChain
  refine iSup_le fun C => iSup_le fun hCA => iSup_le fun hC => ?_
  have hchain : IsChain CompLE C := by
    intro x hx y hy hxy
    rcases hC x hx y hy hxy with h | h
    · exact Or.inl ⟨h.1.le, h.2.le⟩
    · exact Or.inr ⟨h.1.le, h.2.le⟩
  exact le_iSup_of_le C (le_iSup_of_le hCA (le_iSup_of_le hchain le_rfl))

/-- The height is bounded by the strict southwest chain length for every query. -/
theorem sharpness_height_le_southwest_chain (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) (x : Plane) :
    height ψ A x ≤ strictNortheastLongestChain (A ∩ openLL x) := by
  let n := (height ψ A x).toNat
  have hn : (n : ℕ∞) = height ψ A x := ENat.coe_toNat (height_ne_top hA x)
  obtain ⟨C, hC, hch, hCf, hcard⟩ :=
    sharpness_exists_southwest_chain ψ p hp hflat hA n x hn.le
  rw [← hn, ← hcard, hCf.cast_ncard_eq]
  exact le_iSup_of_le C (le_iSup_of_le hC (le_iSup_of_le hch le_rfl))

/-- The height is bounded by the strict northeast chain length for every query. -/
theorem sharpness_height_le_northeast_chain (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    {A : Set Plane} (hA : A.Finite) (x : Plane) :
    height ψ A x ≤ strictNortheastLongestChain (A ∩ openUR x) := by
  let n := (height ψ A x).toNat
  have hn : (n : ℕ∞) = height ψ A x := ENat.coe_toNat (height_ne_top hA x)
  obtain ⟨C, hC, hch, hCf, hcard⟩ :=
    sharpness_exists_northeast_chain ψ p hp hflat hA n x hn.le
  rw [← hn, ← hcard, hCf.cast_ncard_eq]
  exact le_iSup_of_le C (le_iSup_of_le hC (le_iSup_of_le hch le_rfl))

end ParetoPeeling
