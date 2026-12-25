import ParetoPeeling.Defs.Compatible
import ParetoPeeling.Steps.Corrected.ConstantConvexSupport
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Supporting covectors for compatible convex domains -/

open Set
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- A cone supporting an open convex domain admits a nonzero supporting
covector that is nonnegative on the cone. -/
theorem exists_support_covector_nonneg_on_cone {U Q : Set Plane} {x : Plane}
    (hUo : IsOpen U) (hUconv : Convex ℝ U) (hUne : U.Nonempty)
    (hQ : Q ∈ supportingCones U x) :
    ∃ p : Plane, p ≠ 0 ∧ (∀ y ∈ closure U, ⟪p, y⟫_ℝ ≤ ⟪p, x⟫_ℝ) ∧
      ∀ q ∈ Q, 0 ≤ ⟪p, q⟫_ℝ := by
  have hdisj : Disjoint U (x +ᵥ Q) := by
    refine disjoint_left.mpr ?_
    intro y hyU hyQ
    have hyfront := hQ.2.2 ⟨hyQ, subset_closure hyU⟩
    have hyNot : y ∉ U := by
      rw [frontier, hUo.interior_eq] at hyfront
      exact hyfront.2
    exact hyNot hyU
  obtain ⟨f, b, hfU, hfQ⟩ :=
    geometric_hahn_banach_open hUconv hUo (hQ.1.1.vadd x) hdisj
  have hfcl : ∀ y ∈ closure U, f y ≤ b := by
    apply closure_minimal (show U ⊆ {y | f y ≤ b} from fun y hy => (hfU y hy).le)
    exact isClosed_le f.continuous continuous_const
  have hxQ : x ∈ x +ᵥ Q := by
    exact ⟨0, hQ.1.2.1, by simp⟩
  have hfx : f x = b := le_antisymm (hfcl x hQ.2.1.2) (hfQ x hxQ)
  let p : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hp : ∀ y : Plane, ⟪p, y⟫_ℝ = f y := fun _ => InnerProductSpace.toDual_symm_apply
  refine ⟨p, ?_, ?_, ?_⟩
  · intro hp0
    obtain ⟨y, hy⟩ := hUne
    have hlt := hfU y hy
    rw [← hfx, ← hp, ← hp, hp0] at hlt
    simp at hlt
  · intro y hy
    rw [hp, hp, hfx]
    exact hfcl y hy
  · intro q hq
    have hxq : x + q ∈ x +ᵥ Q := ⟨q, hq, rfl⟩
    have h := hfQ (x + q) hxq
    rw [← hfx, f.map_add] at h
    rw [hp]
    linarith

/-- Compatibility supplies a flat cone whose generators have nonnegative
pairing with a supporting covector at the boundary. -/
theorem exists_compatible_boundary_support (φ : PlanarNorm) {U : Set Plane}
    (hUo : IsOpen U) (hUconv : Convex ℝ U) (hUne : U.Nonempty)
    (hUb : Bornology.IsBounded U) (hcomp : IsCompatible φ U)
    {x : Plane} (hx : x ∈ frontier U) :
    ∃ k ∈ φ.cornerSet, ∃ p : Plane, p ≠ 0 ∧
      constantConvexSupport (closure U) p = ⟪p, x⟫_ℝ ∧
      0 ≤ ⟪p, φ.flatW k⟫_ℝ ∧ 0 ≤ ⟪p, φ.flatV k⟫_ℝ := by
  obtain ⟨Q, hQ, k, hk, hsub⟩ := hcomp x hx
  obtain ⟨p, hpne, hsupport, hcone⟩ :=
    exists_support_covector_nonneg_on_cone hUo hUconv hUne hQ
  have hw : φ.flatW k ∈ φ.flatCone k := ⟨1, 0, by norm_num, by norm_num, by simp⟩
  have hv : φ.flatV k ∈ φ.flatCone k := ⟨0, 1, by norm_num, by norm_num, by simp⟩
  refine ⟨k, hk, p, hpne, ?_, hcone _ (hsub hw), hcone _ (hsub hv)⟩
  apply le_antisymm
  · apply csSup_le
    · exact ⟨⟪p, x⟫_ℝ, x, frontier_subset_closure hx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hsupport y hy
  · exact inner_le_constantConvexSupport hUb.isCompact_closure p (frontier_subset_closure hx)

end ParetoPeeling
