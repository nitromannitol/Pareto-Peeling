import ParetoPeeling.Steps.Thm81.TalagrandProjection
import Mathlib.Data.Fin.Tuple.Basic

/-! # Projection bound for convex distance

Splitting off one coordinate gives a bound in terms of the projection,
including the case of an empty section.
-/

open Set
open scoped BigOperators

namespace ParetoPeeling.HigherDim

/-- The convex distance is bounded by the projection distance and one. -/
theorem talagrandConvexDistance_cons_le_projection
    {n : ℕ} {α : Fin (n + 1) → Type} [∀ i, DecidableEq (α i)]
    (A : Set (∀ i, α i)) (hA : A.Nonempty) (x : ∀ i : Fin n, α i.succ) (y : α 0) :
    talagrandConvexDistance A (Fin.cons y x) ≤
      Real.sqrt ((talagrandConvexDistance (Fin.tail '' A) x) ^ 2 + 1) := by
  classical
  let A' : Set ((∀ i : Fin n, α i.succ) × α 0) :=
    (fun p => Fin.cons p.2 p.1) ⁻¹' A
  have hA' : A'.Nonempty := by
    obtain ⟨z, hz⟩ := hA
    refine ⟨(Fin.tail z, z 0), ?_⟩
    simpa [A'] using hz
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
    have hbound := weighted_product_inf_le_projection_sqrt A' hA' x y
      (fun i => w i.succ) (fun i => hw i.succ) (w 0) (hw 0) hn
    change sInf (f '' A) ≤ _
    rw [himage]
    simpa only [g, hproj] using hbound

end ParetoPeeling.HigherDim
