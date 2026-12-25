import ParetoPeeling.Steps.Thm81.ChainHeightUnion
import ParetoPeeling.Steps.Thm81.BoundarySlabGeometry

/-! Peeling heights bounded by finitely many cone-chain heights. -/

open Set
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A finite cover of the query cone by sets with bounded cone-chain heights
bounds the peeling height by the sum of those bounds. -/
theorem height_toNat_le_card_mul_of_cone_cover {d : ℕ} (k : Fin d) (s : Bool)
    {A : Set (Space d)} (hA : A.Finite) (y : Space d)
    {ι : Type*} [Fintype ι] (S : ι → Set (Space d)) (m : ℕ)
    (hcover : {z | z ∈ A ∧ z - y ∈ linfCone k s} ⊆ ⋃ i, S i)
    (hbound : ∀ i, coneLongestChain (linfCone k s) (S i) ≤ (m : ℕ∞)) :
    (height linfNorm A y).toNat ≤ Fintype.card ι * m := by
  classical
  let B : Set (Space d) := {z | z ∈ A ∧ z - y ∈ linfCone k s}
  have hchain : coneLongestChain (linfCone k s) B ≤
      ((Fintype.card ι * m : ℕ) : ℕ∞) := by
    rw [coneLongestChain_eq_chainHeight]
    calc
      _ ≤ (⋃ i ∈ Finset.univ, S i).chainHeight (ConeLE (linfCone k s)) := by
        apply Set.chainHeight_mono
        simpa only [Finset.mem_univ, iUnion_true] using hcover
      _ ≤ ∑ i ∈ Finset.univ, (S i).chainHeight (ConeLE (linfCone k s)) :=
        chainHeight_finset_biUnion_le _ _ _
      _ ≤ ∑ _i ∈ Finset.univ, (m : ℕ∞) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [← coneLongestChain_eq_chainHeight] using hbound i
      _ = _ := by simp
  have hn := height_toNat_le_add_coneLongestChain k s hA y 0
  have ht := ENat.toNat_le_toNat hchain (ENat.coe_ne_top _)
  have hn' : (height linfNorm A y).toNat ≤ (coneLongestChain (linfCone k s) B).toNat := by
    simpa [B] using hn
  exact hn'.trans (by simpa using ht)

/-- For an avoiding base point, thin facet slabs bound every nearby query. -/
theorem height_toNat_le_facets_of_avoiding {d : ℕ} (k : Fin d) (s : Bool)
    (hother : ∃ j : Fin d, j ≠ k) {A : Set (Space d)} (hA : A.Finite)
    (x y : Space d) {r : ℝ} (hy : ‖y - x‖ ≤ r)
    (havoid : ∀ z ∈ A, z - x ∉ linfCone k s) (m : ℕ)
    (hbound : ∀ j : Fin d, j ≠ k → ∀ b : Bool,
      coneLongestChain (linfCone k s)
        {z | z ∈ A ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
          coneFacet k j s b (z - x) < 0} ≤ (m : ℕ∞)) :
    (height linfNorm A y).toNat ≤ (d * 2) * m := by
  classical
  let S : Fin d × Bool → Set (Space d) := fun p =>
    {z | p.1 ≠ k ∧ z ∈ A ∧ -2 * r ≤ coneFacet k p.1 s p.2 (z - x) ∧
      coneFacet k p.1 s p.2 (z - x) < 0}
  have hcover : {z | z ∈ A ∧ z - y ∈ linfCone k s} ⊆ ⋃ p, S p := by
    intro z hz
    obtain ⟨j, hj, b, hl, hu⟩ := exists_thin_coneFacet k s hother x y z hy hz.2 (havoid z hz.1)
    exact mem_iUnion.mpr ⟨(j, b), hj, hz.1, hl, hu⟩
  have hb : ∀ p, coneLongestChain (linfCone k s) (S p) ≤ (m : ℕ∞) := by
    rintro ⟨j, b⟩
    by_cases hj : j = k
    · have he : S (j, b) = ∅ := by simp [S, hj]
      simp [he, coneLongestChain_eq_chainHeight]
    · have hs : S (j, b) ⊆ {z | z ∈ A ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
          coneFacet k j s b (z - x) < 0} := by
        intro z hz
        exact hz.2
      have hm : coneLongestChain (linfCone k s) (S (j, b)) ≤
          coneLongestChain (linfCone k s)
            {z | z ∈ A ∧ -2 * r ≤ coneFacet k j s b (z - x) ∧
              coneFacet k j s b (z - x) < 0} := by
        simp only [coneLongestChain_eq_chainHeight]
        exact Set.chainHeight_mono _ _ _ hs
      exact hm.trans (hbound j hj b)
  simpa using height_toNat_le_card_mul_of_cone_cover k s hA y S m hcover hb

end ParetoPeeling.HigherDim
