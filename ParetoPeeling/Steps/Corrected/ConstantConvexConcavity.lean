import ParetoPeeling.Steps.Corrected.ConstantConvexEnvelope
import ParetoPeeling.Proofs.Sec1.Hamiltonian
import Mathlib.Analysis.Convex.Continuous

/-! # Concavity of the constant-density envelope -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The support-function envelope is concave on a bounded convex closure. -/
theorem constantConvexEnvelope_concaveOn (φ : PlanarNorm) (hφ : φ.HasBoundaryFacet)
    {U : Set Plane} (hUb : Bornology.IsBounded U) (hUconv : Convex ℝ U) (c : ℝ) :
    ConcaveOn ℝ (closure U) (constantConvexEnvelope φ U c) := by
  obtain ⟨p₀, hp₀⟩ := φ.exists_effHamiltonian_pos hφ
  refine ⟨hUconv.closure, ?_⟩
  intro x hx y hy a b ha hb hab
  let F : Plane → Plane → ℝ := fun x p =>
    (constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ) / Real.sqrt (φ.effHamiltonian p)
  let S : Plane → Set ℝ := fun x => (F x) '' {p | 0 < φ.effHamiltonian p}
  have hbounded (z : Plane) (hz : z ∈ closure U) : BddBelow (S z) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (inner_le_constantConvexSupport hUb.isCompact_closure p hz))
      (Real.sqrt_nonneg _)
  have hne (z : Plane) : (S z).Nonempty := ⟨F z p₀, p₀, hp₀, rfl⟩
  have hconc : a * sInf (S x) + b * sInf (S y) ≤ sInf (S (a • x + b • y)) := by
    apply le_csInf (hne _)
    rintro _ ⟨p, hp, rfl⟩
    have hxp : sInf (S x) ≤ F x p := csInf_le (hbounded x hx) ⟨p, hp, rfl⟩
    have hyp : sInf (S y) ≤ F y p := csInf_le (hbounded y hy) ⟨p, hp, rfl⟩
    have hcombine : a * F x p + b * F y p = F (a • x + b • y) p := by
      dsimp [F]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      congr 1
      have hprod := congrArg (fun t : ℝ => t * constantConvexSupport (closure U) p) hab
      nlinarith [hprod]
    rw [← hcombine]
    exact add_le_add (mul_le_mul_of_nonneg_left hxp ha) (mul_le_mul_of_nonneg_left hyp hb)
  change a * (Real.sqrt c * sInf (S x)) + b * (Real.sqrt c * sInf (S y)) ≤
    Real.sqrt c * sInf (S (a • x + b • y))
  have h := mul_le_mul_of_nonneg_left hconc (Real.sqrt_nonneg c)
  nlinarith

/-- In the open convex domain the envelope is locally Lipschitz. -/
theorem constantConvexEnvelope_locallyLipschitzOn (φ : PlanarNorm)
    (hφ : φ.HasBoundaryFacet) {U : Set Plane} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUconv : Convex ℝ U) (c : ℝ) :
    LocallyLipschitzOn U (constantConvexEnvelope φ U c) := by
  exact ((constantConvexEnvelope_concaveOn φ hφ hUb hUconv c).subset
    subset_closure hUconv).locallyLipschitzOn hUo

/-- In particular, the envelope is continuous in the domain. -/
theorem constantConvexEnvelope_continuousOn (φ : PlanarNorm)
    (hφ : φ.HasBoundaryFacet) {U : Set Plane} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUconv : Convex ℝ U) (c : ℝ) :
    ContinuousOn (constantConvexEnvelope φ U c) U :=
  (constantConvexEnvelope_locallyLipschitzOn φ hφ hUo hUb hUconv c).continuousOn

end ParetoPeeling
