import ParetoPeeling.Steps.Corrected.ConstantConvexBoundaryHamiltonian
import ParetoPeeling.Steps.Corrected.ConstantConvexBoundaryContinuity
import ParetoPeeling.Steps.Corrected.ConstantConvexHomogeneity

/-! # Boundary values of the support envelope -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- At a compatible boundary point, a perturbed support covector shows that
the constant-density envelope vanishes. -/
theorem constantConvexEnvelope_eq_zero_on_frontier (φ : PlanarNorm)
    {U : Set Plane} (hUo : IsOpen U) (hUconv : Convex ℝ U) (hUne : U.Nonempty)
    (hUb : Bornology.IsBounded U) (hcomp : IsCompatible φ U) (c : ℝ)
    {x : Plane} (hx : x ∈ frontier U) : constantConvexEnvelope φ U c x = 0 := by
  obtain ⟨k, hk, p, hp, hsupport, hpw, hpv⟩ :=
    exists_compatible_boundary_support φ hUo hUconv hUne hUb hcomp hx
  obtain ⟨q, hqw, hqv⟩ := exists_flatCone_strict_covector φ hk
  obtain ⟨A, hA, hH⟩ := flatCone_effHamiltonian_perturbation φ hk hp hpw hpv hqw hqv
  let C := constantConvexSupport (closure U) q - ⟪q, x⟫_ℝ
  let D := Real.sqrt c * C / Real.sqrt A
  have hxcl : x ∈ closure U := frontier_subset_closure hx
  have hC : 0 ≤ C := sub_nonneg.mpr (inner_le_constantConvexSupport hUb.isCompact_closure q hxcl)
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (Real.sqrt_nonneg c) hC) hsA.le
  have hbound : ∀ t : ℝ, 0 < t → constantConvexEnvelope φ U c x ≤ D * t := by
    intro t ht
    have hH' := hH (t ^ 2) (sq_nonneg t)
    have hHpos : 0 < φ.effHamiltonian (p + (t ^ 2) • q) :=
      lt_of_lt_of_le (mul_pos hA (sq_pos_of_pos ht)) hH'
    have hden : t * Real.sqrt A ≤ Real.sqrt (φ.effHamiltonian (p + (t ^ 2) • q)) := by
      calc
        t * Real.sqrt A = Real.sqrt (A * t ^ 2) := by
          rw [Real.sqrt_mul hA.le, Real.sqrt_sq ht.le]
          ring
        _ ≤ _ := Real.sqrt_le_sqrt hH'
    have hdenpos : 0 < Real.sqrt (φ.effHamiltonian (p + (t ^ 2) • q)) :=
      lt_of_lt_of_le (mul_pos ht hsA) hden
    have hgap : constantConvexSupport (closure U) (p + (t ^ 2) • q) -
        ⟪p + (t ^ 2) • q, x⟫_ℝ ≤ t ^ 2 * C := by
      have hadd := constantConvexSupport_add_le hUb.isCompact_closure
        ⟨x, hxcl⟩ p ((t ^ 2) • q)
      rw [constantConvexSupport_smul_nonneg (closure U) q (sq_nonneg t)] at hadd
      rw [inner_add_left, real_inner_smul_left]
      dsimp [C]
      rw [hsupport] at hadd
      nlinarith
    have hratio : (t ^ 2 * C) / Real.sqrt (φ.effHamiltonian (p + (t ^ 2) • q)) ≤
        t * C / Real.sqrt A := by
      apply (div_le_div_iff₀ hdenpos hsA).2
      have hmul := mul_le_mul_of_nonneg_left hden (mul_nonneg ht.le hC)
      nlinarith [hmul]
    have hupper := constantConvexEnvelope_le φ hUb c hxcl hHpos
    have hnum := div_le_div_of_nonneg_right hgap
      (Real.sqrt_nonneg (φ.effHamiltonian (p + (t ^ 2) • q)))
    have h := hupper.trans (mul_le_mul_of_nonneg_left (hnum.trans hratio) (Real.sqrt_nonneg c))
    dsimp [D]
    calc
      constantConvexEnvelope φ U c x ≤ Real.sqrt c * (t * C / Real.sqrt A) := h
      _ = Real.sqrt c * C / Real.sqrt A * t := by ring
  apply le_antisymm ?_ (constantConvexEnvelope_nonneg φ hUb c hxcl)
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := ε / (D + 1)
  have ht : 0 < t := div_pos hε (by linarith)
  have hb := hbound t ht
  have hsmall : D * t ≤ ε := by
    dsimp [t]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < D + 1 by linarith)).2
    nlinarith
  linarith

/-- The support envelope is continuous on the closure of a compatible
open convex domain. -/
theorem constantConvexEnvelope_continuousOn_closure (φ : PlanarNorm)
    (hφ : φ.HasBoundaryFacet) {U : Set Plane} (hUo : IsOpen U)
    (hUconv : Convex ℝ U) (hUne : U.Nonempty) (hUb : Bornology.IsBounded U)
    (hcomp : IsCompatible φ U) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (constantConvexEnvelope φ U c) (closure U) := by
  apply constantConvexEnvelope_continuousOn_closure_of_boundary_zero φ hφ hUo hUb hUconv hc
  intro x hx
  exact constantConvexEnvelope_eq_zero_on_frontier φ hUo hUconv hUne hUb hcomp c hx

end ParetoPeeling
