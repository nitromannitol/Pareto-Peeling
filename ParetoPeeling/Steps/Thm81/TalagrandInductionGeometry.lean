import ParetoPeeling.Steps.Thm81.TalagrandSplitBound
import Mathlib.Data.Fin.Tuple.Basic

/-! # The convex-distance induction estimate

Splitting off one coordinate bounds the convex distance by the section and
projection expression in Talagrand (1995), equation (4.1.7).
-/

open Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- Talagrand's section and projection estimate for convex distance. -/
theorem talagrandConvexDistance_cons_le
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (x : ∀ i : Fin n, α i.succ) (y : α 0)
    (hsec : {z | Fin.cons y z ∈ A}.Nonempty)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    talagrandConvexDistance A (Fin.cons y x) ≤
      Real.sqrt (θ * (talagrandConvexDistance {z | Fin.cons y z ∈ A} x) ^ 2 +
        (1 - θ) * (talagrandConvexDistance (Fin.tail '' A) x) ^ 2 + (1 - θ) ^ 2) := by
  classical
  let A' : Set ((∀ i : Fin n, α i.succ) × α 0) :=
    (fun p => Fin.cons p.2 p.1) ⁻¹' A
  have hA : A.Nonempty := by
    obtain ⟨z, hz⟩ := hsec
    exact ⟨Fin.cons y z, hz⟩
  have hsec' : {z | (z, y) ∈ A'}.Nonempty := hsec
  have hproj : Prod.fst '' A' = Fin.tail '' A := by
    ext z
    constructor
    · rintro ⟨⟨z', y'⟩, hz', rfl⟩
      exact ⟨Fin.cons y' z', hz', by simp⟩
    · rintro ⟨z', hz', rfl⟩
      refine ⟨(Fin.tail z', z' 0), ?_, rfl⟩
      simpa [A'] using hz'
  conv_lhs => unfold talagrandConvexDistance
  apply csSup_le
  · refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
    · intro i
      exact le_rfl
    · simp
    · simp [Set.Nonempty.image_const hA]
  · rintro z ⟨w, hw, hnorm, rfl⟩
    let f : (∀ i, α i) → ℝ :=
      fun z => ∑ i, if Fin.cons y x i ≠ z i then w i else 0
    let g : ((∀ i : Fin n, α i.succ) × α 0) → ℝ :=
      fun p => (∑ i, if x i ≠ p.1 i then w i.succ else 0) +
        if p.2 = y then 0 else w 0
    have heval (p : (∀ i : Fin n, α i.succ) × α 0) :
        f (Fin.cons p.2 p.1) = g p := by
      by_cases hy : p.2 = y
      · simp [f, g, Fin.sum_univ_succ, hy, eq_comm]
      · simp [f, g, Fin.sum_univ_succ, eq_comm, add_comm]
    have himage : f '' A = g '' A' := by
      ext z
      constructor
      · rintro ⟨z', hz', rfl⟩
        refine ⟨(Fin.tail z', z' 0), ?_, ?_⟩
        · simpa [A'] using hz'
        · simpa using (heval (Fin.tail z', z' 0)).symm
      · rintro ⟨p, hp, rfl⟩
        refine ⟨Fin.cons p.2 p.1, hp, ?_⟩
        exact heval p
    have hn : (∑ i : Fin n, (w i.succ)^2) + (w 0)^2 ≤ 1 := by
      rw [Fin.sum_univ_succ] at hnorm
      linarith
    have hbound := weighted_product_inf_le_sqrt A' x y (fun i => w i.succ)
      (fun i => hw i.succ) (w 0) (hw 0) hn hsec' θ hθ0 hθ1
    change sInf (f '' A) ≤ _
    rw [himage]
    have hsection : {z | (z, y) ∈ A'} = {z | Fin.cons y z ∈ A} := rfl
    simpa only [g, hproj, hsection] using hbound

end ParetoPeeling.HigherDim
