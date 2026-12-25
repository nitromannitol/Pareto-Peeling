import ParetoPeeling.Steps.Thm81.TalagrandHomogeneity
import ParetoPeeling.Steps.Thm81.TalagrandSection
import ParetoPeeling.Steps.Thm81.TalagrandScalar

/-! # Convex-distance bound for a product split

The weighted disagreement infimum on a product set is controlled by the
convex distances to a section and to the projection of the set.
-/

open Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The weighted product bound underlying Talagrand's induction step. -/
theorem weighted_product_inf_le
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    {Y : Type} [DecidableEq Y]
    (A : Set ((∀ i, α i) × Y)) (x : ∀ i, α i) (y : Y)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (a : ℝ) (ha : 0 ≤ a)
    (hsec : {z | (z, y) ∈ A}.Nonempty) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    sInf ((fun p : (∀ i, α i) × Y =>
      (∑ i, if x i ≠ p.1 i then v i else 0) + if p.2 = y then 0 else a) '' A) ≤
      Real.sqrt (∑ i, (v i)^2) *
          (θ * talagrandConvexDistance {z | (z, y) ∈ A} x +
            (1 - θ) * talagrandConvexDistance (Prod.fst '' A) x) +
        (1 - θ) * a := by
  let f : (∀ i, α i) → ℝ := fun z => ∑ i, if x i ≠ z i then v i else 0
  have hf : ∀ z, 0 ≤ f z := by
    intro z
    apply Finset.sum_nonneg
    intro i hi
    split <;> simp_all
  have hproj : (Prod.fst '' A).Nonempty := by
    obtain ⟨z, hz⟩ := hsec
    exact ⟨z, ⟨(z, y), hz, rfl⟩⟩
  have hs := weighted_inf_le_section_projection A y f hf a ha hsec θ hθ0 hθ1
  have hS := weighted_disagreement_inf_le {z | (z, y) ∈ A} hsec x v hv
  have hB := weighted_disagreement_inf_le (Prod.fst '' A) hproj x v hv
  have h1 := mul_le_mul_of_nonneg_left hS hθ0
  have h2 := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hθ1)
  change sInf ((fun p : (∀ i, α i) × Y => f p.1 + if p.2 = y then 0 else a) '' A) ≤ _
  dsimp [f] at hs
  dsimp [f]
  nlinarith

/-- A unit weight on a product is bounded by the quadratic section and
projection expression in Talagrand's induction. -/
theorem weighted_product_inf_le_sqrt
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, DecidableEq (α i)]
    {Y : Type} [DecidableEq Y]
    (A : Set ((∀ i, α i) × Y)) (x : ∀ i, α i) (y : Y)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (a : ℝ) (ha : 0 ≤ a)
    (hnorm : (∑ i, (v i)^2) + a ^ 2 ≤ 1)
    (hsec : {z | (z, y) ∈ A}.Nonempty) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    sInf ((fun p : (∀ i, α i) × Y =>
      (∑ i, if x i ≠ p.1 i then v i else 0) + if p.2 = y then 0 else a) '' A) ≤
      Real.sqrt (θ * (talagrandConvexDistance {z | (z, y) ∈ A} x) ^ 2 +
        (1 - θ) * (talagrandConvexDistance (Prod.fst '' A) x) ^ 2 + (1 - θ) ^ 2) := by
  have huv : (Real.sqrt (∑ i, (v i)^2)) ^ 2 + a ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i hi => sq_nonneg (v i))]
    exact hnorm
  have hquad := talagrand_induction_quadratic_bound
    (u := Real.sqrt (∑ i, (v i)^2)) (v := a)
    (a := talagrandConvexDistance {z | (z, y) ∈ A} x)
    (b := talagrandConvexDistance (Prod.fst '' A) x) hθ0 hθ1 huv
  apply (weighted_product_inf_le A x y v hv a ha hsec θ hθ0 hθ1).trans
  apply Real.le_sqrt_of_sq_le
  nlinarith

end ParetoPeeling.HigherDim
