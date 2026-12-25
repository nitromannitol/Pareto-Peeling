import ParetoPeeling.Steps.Thm81.TalagrandInductionGeometry
import ParetoPeeling.Steps.Thm81.TalagrandProjectionGeometry

/-! # Squared convex-distance induction estimates

These are the squared forms of the two section and projection bounds
used in the exponential-moment induction.
-/

namespace ParetoPeeling.HigherDim

/-- The squared convex distance satisfies Talagrand's section estimate. -/
theorem talagrandConvexDistance_cons_sq_le
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (x : ∀ i : Fin n, α i.succ) (y : α 0)
    (hsec : {z | Fin.cons y z ∈ A}.Nonempty)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (talagrandConvexDistance A (Fin.cons y x)) ^ 2 ≤
      θ * (talagrandConvexDistance {z | Fin.cons y z ∈ A} x) ^ 2 +
        (1 - θ) * (talagrandConvexDistance (Fin.tail '' A) x) ^ 2 + (1 - θ) ^ 2 := by
  have hA : A.Nonempty := by
    obtain ⟨z, hz⟩ := hsec
    exact ⟨Fin.cons y z, hz⟩
  have hexpr : 0 ≤ θ * (talagrandConvexDistance {z | Fin.cons y z ∈ A} x) ^ 2 +
      (1 - θ) * (talagrandConvexDistance (Fin.tail '' A) x) ^ 2 + (1 - θ) ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg hθ0 (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hθ1) (sq_nonneg _))) (sq_nonneg _)
  have hbound := talagrandConvexDistance_cons_le A x y hsec θ hθ0 hθ1
  have hsquare := (sq_le_sq₀ (talagrandConvexDistance_nonneg A hA (Fin.cons y x))
    (Real.sqrt_nonneg _)).2 hbound
  rwa [Real.sq_sqrt hexpr] at hsquare

/-- The squared convex distance has a projection bound even for an empty section. -/
theorem talagrandConvexDistance_cons_sq_le_projection
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (hA : A.Nonempty) (x : ∀ i : Fin n, α i.succ) (y : α 0) :
    (talagrandConvexDistance A (Fin.cons y x)) ^ 2 ≤
      (talagrandConvexDistance (Fin.tail '' A) x) ^ 2 + 1 := by
  have hexpr : 0 ≤ (talagrandConvexDistance (Fin.tail '' A) x) ^ 2 + 1 :=
    add_nonneg (sq_nonneg _) zero_le_one
  have hbound := talagrandConvexDistance_cons_le_projection A hA x y
  have hsquare := (sq_le_sq₀ (talagrandConvexDistance_nonneg A hA (Fin.cons y x))
    (Real.sqrt_nonneg _)).2 hbound
  rwa [Real.sq_sqrt hexpr] at hsquare

end ParetoPeeling.HigherDim
