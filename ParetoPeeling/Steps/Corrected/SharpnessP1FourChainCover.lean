import ParetoPeeling.Steps.Corrected.SharpnessP1ChainDecomposition
import ParetoPeeling.Steps.Corrected.SharpnessP1BackgroundGeometry

/-! # Four-piece decompositions of ordered chains -/

open Set

namespace ParetoPeeling

/-- Scaled longest chains are subadditive across a four-set cover. -/
theorem sharpnessP1_scaled_chain_le_of_four_cover (X S A B C D : Set Plane)
    (hX : X.Finite) (hcover : S ⊆ A ∪ B ∪ C ∪ D) (t : ℝ) (ht : 0 ≤ t) :
    t * ((longestChain (X ∩ S)).toNat : ℝ) ≤
      t * ((longestChain (X ∩ A)).toNat : ℝ) +
      t * ((longestChain (X ∩ B)).toNat : ℝ) +
      t * ((longestChain (X ∩ C)).toNat : ℝ) +
      t * ((longestChain (X ∩ D)).toNat : ℝ) := by
  have h1 := sharpnessP1_scaled_chain_le_of_cover X S (A ∪ B ∪ C) D hX hcover t ht
  have h2 := sharpnessP1_scaled_chain_le_of_cover X (A ∪ B ∪ C) (A ∪ B) C hX subset_rfl t ht
  have h3 := sharpnessP1_scaled_chain_le_of_cover X (A ∪ B) A B hX subset_rfl t ht
  linarith

/-- Restricting every piece of a cover to the query set preserves the cover. -/
theorem sharpnessP1_restrict_four_cover {S A B C D : Set Plane}
    (hcover : S ⊆ A ∪ B ∪ C ∪ D) :
    S ⊆ (S ∩ A) ∪ (S ∩ B) ∪ (S ∩ C) ∪ (S ∩ D) := by
  intro x hx
  rcases hcover hx with ((ha | hb) | hc) | hd
  · exact Or.inl (Or.inl (Or.inl ⟨hx, ha⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hx, hb⟩))
  · exact Or.inl (Or.inr ⟨hx, hc⟩)
  · exact Or.inr ⟨hx, hd⟩

/-- A southwest query can use the core intersected with its own ordered
region, while the background and transition sets are fixed for all queries. -/
theorem sharpnessP1_southwest_fixed_cover (ε R : ℝ) (hR : 2 < R) (q : Plane)
    (hq0 : q 0 < 1) (hq1 : q 1 < 1) :
    {z : Plane | z 0 < q 0 ∧ z 1 < q 1} ⊆
      (sharpnessCore R ∩ {z : Plane | z 0 < q 0 ∧ z 1 < q 1}) ∪
      {z : Plane | z 0 < 1 ∧ z 1 < 1 ∧ (z 0 ≤ -R - ε ∨ z 1 ≤ -1 - ε)} ∪
      rect (pt (-R-ε) (-1-ε)) (pt (-R) 1) ∪
      rect (pt (-R-ε) (-1-ε)) (pt 1 (-1)) := by
  intro z hz
  rcases sharpnessP1_southwest_cover ε R hR q hq0 hq1 hz with ((hc | hb) | hs) | hs
  · exact Or.inl (Or.inl (Or.inl ⟨hc, hz⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hz.1.trans hq0, hz.2.trans hq1, hb⟩))
  · exact Or.inl (Or.inr (by simpa only [rect, mem_setOf_eq, pt_zero, pt_one] using hs))
  · exact Or.inr (by simpa only [rect, mem_setOf_eq, pt_zero, pt_one] using hs)

/-- The corresponding fixed cover for northeast queries. -/
theorem sharpnessP1_northeast_fixed_cover (ε R : ℝ) (hR : 2 < R) (q : Plane)
    (hq0 : -1 < q 0) (hq1 : -1 < q 1) :
    {z : Plane | q 0 < z 0 ∧ q 1 < z 1} ⊆
      (sharpnessCore R ∩ {z : Plane | q 0 < z 0 ∧ q 1 < z 1}) ∪
      {z : Plane | -1 < z 0 ∧ -1 < z 1 ∧ (1 + ε ≤ z 0 ∨ R + ε ≤ z 1)} ∪
      rect (pt 1 (-1)) (pt (1+ε) (R+ε)) ∪
      rect (pt (-1) R) (pt (1+ε) (R+ε)) := by
  intro z hz
  rcases sharpnessP1_northeast_cover ε R hR q hq0 hq1 hz with ((hc | hb) | hs) | hs
  · exact Or.inl (Or.inl (Or.inl ⟨hc, hz⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hq0.trans hz.1, hq1.trans hz.2, hb⟩))
  · exact Or.inl (Or.inr (by simpa only [rect, mem_setOf_eq, pt_zero, pt_one] using hs))
  · exact Or.inr (by simpa only [rect, mem_setOf_eq, pt_zero, pt_one] using hs)

end ParetoPeeling
