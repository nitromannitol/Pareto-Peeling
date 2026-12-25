import ParetoPeeling.Steps.Thm81.TalagrandSplitBound

/-! # Projection estimate for convex-distance induction

The projection estimate also applies when the current coordinate has an
empty section.
-/

open Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The weighted infimum is bounded by the projection infimum plus the
weight of the separated coordinate. -/
theorem weighted_inf_le_projection
    {X Y : Type} [DecidableEq Y] (A : Set (X × Y)) (hne : A.Nonempty)
    (y : Y) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (a : ℝ) (ha : 0 ≤ a) :
    sInf ((fun p : X × Y => f p.1 + if p.2 = y then 0 else a) '' A) ≤
      sInf (f '' (Prod.fst '' A)) + a := by
  let g : X × Y → ℝ := fun p => f p.1 + if p.2 = y then 0 else a
  have hb : BddBelow (g '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨x, z⟩, hz, rfl⟩
    dsimp [g]
    split <;> linarith [hf x]
  have hproj : sInf (g '' A) - a ≤ sInf (f '' (Prod.fst '' A)) := by
    apply le_csInf ((hne.image Prod.fst).image f)
    rintro _ ⟨x, ⟨⟨x', z⟩, hz, rfl⟩, rfl⟩
    have h := csInf_le hb ⟨(x', z), hz, rfl⟩
    dsimp [g] at h
    split_ifs at h <;> linarith
  change sInf (g '' A) ≤ _
  linarith

/-- For a unit weight, the projection controls the weighted infimum even
when the corresponding section is empty. -/
theorem weighted_product_inf_le_projection_sqrt
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    {Y : Type} [DecidableEq Y]
    (A : Set ((∀ i, α i) × Y)) (hne : A.Nonempty) (x : ∀ i, α i) (y : Y)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (a : ℝ) (ha : 0 ≤ a)
    (hnorm : (∑ i, (v i)^2) + a ^ 2 ≤ 1) :
    sInf ((fun p : (∀ i, α i) × Y =>
      (∑ i, if x i ≠ p.1 i then v i else 0) + if p.2 = y then 0 else a) '' A) ≤
      Real.sqrt ((talagrandConvexDistance (Prod.fst '' A) x) ^ 2 + 1) := by
  let f : (∀ i, α i) → ℝ := fun z => ∑ i, if x i ≠ z i then v i else 0
  have hf : ∀ z, 0 ≤ f z := by
    intro z
    apply Finset.sum_nonneg
    intro i hi
    split <;> simp_all
  have hs := weighted_inf_le_projection A hne y f hf a ha
  have hB := weighted_disagreement_inf_le (Prod.fst '' A) (hne.image Prod.fst) x v hv
  have hmid : sInf ((fun p : (∀ i, α i) × Y =>
      (∑ i, if x i ≠ p.1 i then v i else 0) + if p.2 = y then 0 else a) '' A) ≤
      Real.sqrt (∑ i, (v i)^2) * talagrandConvexDistance (Prod.fst '' A) x + a := by
    dsimp [f] at hs
    linarith
  have huv : (Real.sqrt (∑ i, (v i)^2)) ^ 2 + a ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i hi => sq_nonneg (v i))]
    exact hnorm
  have hquad := talagrand_induction_quadratic_bound
    (u := Real.sqrt (∑ i, (v i)^2)) (v := a)
    (a := 0) (b := talagrandConvexDistance (Prod.fst '' A) x)
    (θ := 0) (by norm_num) (by norm_num) huv
  apply hmid.trans
  apply Real.le_sqrt_of_sq_le
  nlinarith

end ParetoPeeling.HigherDim
