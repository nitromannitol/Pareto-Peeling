import ParetoPeeling.Statements.Thm11Sharpness
import ParetoPeeling.Proofs.Sec4.Prop43Refutation

/-! # Height comparison from interior Pareto-hull inclusion

The four-witness construction in Theorems K and L compares each finite-cloud
interior hull with its ℓ¹ counterpart. This propagates through all peel layers.
-/

open Set
open scoped Pointwise

namespace ParetoPeeling

/-- Inclusion of finite-cloud interior hulls propagates through every peel layer. -/
theorem sharpness_interior_peel_subset (φ ψ : PlanarNorm) (A : Set Plane) (hA : A.Finite)
    (hHull : ∀ B : Set Plane, B.Finite →
      interior (paretoHull φ B) ⊆ interior (paretoHull ψ B)) :
    ∀ k : ℕ, interior (peel φ A k) ⊆ interior (peel ψ A k) := by
  intro k
  induction k with
  | zero => simp [peel]
  | succ k ih =>
    rw [peel_succ, peel_succ]
    exact (hHull _ (hA.subset inter_subset_left)).trans
      (interior_mono (paretoHull_mono ψ (inter_subset_inter_right A ih)))

/-- The corresponding finite-cloud height comparison, with no exceptional query points. -/
theorem sharpness_height_le (φ ψ : PlanarNorm) (A : Set Plane) (hA : A.Finite)
    (hHull : ∀ B : Set Plane, B.Finite →
      interior (paretoHull φ B) ⊆ interior (paretoHull ψ B)) (x : Plane) :
    height φ A x ≤ height ψ A x := by
  unfold height
  apply Set.encard_le_encard
  intro k hk
  exact ⟨hk.1, sharpness_interior_peel_subset φ ψ A hA hHull k hk.2⟩

/-- Four quadrant witnesses imply domination of the ℓ¹ peeling height. -/
theorem sharpness_ellOne_height_le (ψ : PlanarNorm) (A : Set Plane) (hA : A.Finite)
    (hFour : ∀ (B : Set Plane), B.Finite → ∀ x : Plane,
      (B ∩ Prop43Refutation.openUL x).Nonempty →
      (B ∩ Prop43Refutation.openUR x).Nonempty →
      (B ∩ Prop43Refutation.openLL x).Nonempty →
      (B ∩ Prop43Refutation.openLR x).Nonempty →
      x ∈ interior (paretoHull ψ B)) (x : Plane) :
    height Lemma23Counterexample.ellOne A x ≤ height ψ A x := by
  apply sharpness_height_le _ ψ A hA
  intro B hB y hy
  have h := (Prop43Refutation.prop43RefQuadrantHullStep_holds B hB y).1 hy
  exact hFour B hB y h.1 h.2.1 h.2.2.1 h.2.2.2

/-- In adapted coordinates, the four quadrant witnesses satisfy the four-cone
condition of Lemma 6.2 even when the norm has additional facets or round arcs. -/
theorem sharpness_four_quadrants (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    (B : Set Plane) (hB : B.Finite) (x : Plane)
    (hUL : (B ∩ Prop43Refutation.openUL x).Nonempty)
    (hUR : (B ∩ Prop43Refutation.openUR x).Nonempty)
    (hLL : (B ∩ Prop43Refutation.openLL x).Nonempty)
    (hLR : (B ∩ Prop43Refutation.openLR x).Nonempty) :
    x ∈ interior (paretoHull ψ B) := by
  obtain ⟨aUL, haUL, hqUL⟩ := hUL
  obtain ⟨aUR, haUR, hqUR⟩ := hUR
  obtain ⟨aLL, haLL, hqLL⟩ := hLL
  obtain ⟨aLR, haLR, hqLR⟩ := hLR
  apply (lemma62 thm21 ψ B hB).2 x p hp
  refine ⟨aUR, aLL, aUL, aLR, ⟨?_, haUR⟩, ⟨?_, haLL⟩,
    ⟨?_, haUL⟩, ⟨?_, haLR⟩⟩
  · rw [mem_vadd_set_iff_sub_mem, hflat]
    simp only [Set.mem_setOf_eq, PiLp.sub_apply]
    exact ⟨sub_pos.mpr hqUR.1, sub_pos.mpr hqUR.2⟩
  · rw [mem_vadd_set_iff_sub_mem, Set.mem_neg, hflat]
    simp only [Set.mem_setOf_eq, PiLp.neg_apply, PiLp.sub_apply]
    exact ⟨neg_pos.mpr (sub_neg.mpr hqLL.1), neg_pos.mpr (sub_neg.mpr hqLL.2)⟩
  · rw [mem_vadd_set_iff_sub_mem, hfacet]
    simp only [Set.mem_setOf_eq, PiLp.sub_apply]
    exact ⟨sub_neg.mpr hqUL.1, sub_pos.mpr hqUL.2⟩
  · rw [mem_vadd_set_iff_sub_mem, Set.mem_neg, hfacet]
    simp only [Set.mem_setOf_eq, PiLp.neg_apply, PiLp.sub_apply]
    exact ⟨neg_neg_of_pos (sub_pos.mpr hqLR.1), neg_pos.mpr (sub_neg.mpr hqLR.2)⟩

/-- The height comparison in adapted coordinates. -/
theorem sharpness_adapted_height_le (ψ : PlanarNorm) (p : Plane) (hp : p ∈ ψ.cornerSet)
    (hflat : interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1})
    (hfacet : interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1})
    (A : Set Plane) (hA : A.Finite) (x : Plane) :
    height Lemma23Counterexample.ellOne A x ≤ height ψ A x :=
  sharpness_ellOne_height_le ψ A hA (sharpness_four_quadrants ψ p hp hflat hfacet) x

end ParetoPeeling
