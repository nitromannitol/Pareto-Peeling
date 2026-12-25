import ParetoPeeling.Steps.Corrected.ConstantConvexBoundaryGeometry
import ParetoPeeling.Proofs.Sec2.Duality

/-! # Hamiltonian bounds for boundary perturbations -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- Every flat-cone term is bounded above by the effective Hamiltonian. -/
theorem flatCone_term_le_effHamiltonian (φ : PlanarNorm) {k : Plane}
    (hk : k ∈ φ.cornerSet) (ξ : Plane) :
    (⟪ξ, φ.flatV k⟫_ℝ * ⟪ξ, φ.flatW k⟫_ℝ) /
      |cross (φ.flatV k) (φ.flatW k)| ≤ φ.effHamiltonian ξ := by
  have h : (((⟪ξ, φ.flatV k⟫_ℝ * ⟪ξ, φ.flatW k⟫_ℝ) /
      |cross (φ.flatV k) (φ.flatW k)| : ℝ) : EReal) ≤ φ.effHamiltonianE ξ := by
    unfold PlanarNorm.effHamiltonianE
    exact le_trans (le_iSup_of_le k (le_iSup
      (fun _ : k ∈ φ.cornerSet => (((⟪ξ, φ.flatV k⟫_ℝ * ⟪ξ, φ.flatW k⟫_ℝ) /
        |cross (φ.flatV k) (φ.flatW k)| : ℝ) : EReal)) hk)) (le_max_left _ _)
  rw [φ.effHamiltonianE_eq_coe (prop26 φ).1 ξ] at h
  exact_mod_cast h

/-- Adding a strictly positive flat-cone covector raises the Hamiltonian
at least linearly in the perturbation parameter. -/
theorem flatCone_effHamiltonian_perturbation (φ : PlanarNorm) {k p q : Plane}
    (hk : k ∈ φ.cornerSet) (hp : p ≠ 0)
    (hpw : 0 ≤ ⟪p, φ.flatW k⟫_ℝ) (hpv : 0 ≤ ⟪p, φ.flatV k⟫_ℝ)
    (hqw : 0 < ⟪q, φ.flatW k⟫_ℝ) (hqv : 0 < ⟪q, φ.flatV k⟫_ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 0 ≤ t →
      A * t ≤ φ.effHamiltonian (p + t • q) := by
  let J := |cross (φ.flatV k) (φ.flatW k)|
  have hJ : 0 < J := PlanarNorm.abs_cross_flatV_flatW_pos hk
  have hcoef : 0 < ⟪p, φ.flatV k⟫_ℝ * ⟪q, φ.flatW k⟫_ℝ +
      ⟪q, φ.flatV k⟫_ℝ * ⟪p, φ.flatW k⟫_ℝ := by
    rcases flatCone_covector_strict_on_generator φ hk hp hpw hpv with hw | hv
    · positivity
    · positivity
  refine ⟨(⟪p, φ.flatV k⟫_ℝ * ⟪q, φ.flatW k⟫_ℝ +
    ⟪q, φ.flatV k⟫_ℝ * ⟪p, φ.flatW k⟫_ℝ) / J, div_pos hcoef hJ, ?_⟩
  intro t ht
  apply le_trans _ (flatCone_term_le_effHamiltonian φ hk (p + t • q))
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  change _ ≤ (_ * _) / J
  apply (le_div_iff₀ hJ).2
  have hprod : 0 ≤ ⟪p, φ.flatV k⟫_ℝ * ⟪p, φ.flatW k⟫_ℝ := mul_nonneg hpv hpw
  have hquad : 0 ≤ (t * ⟪q, φ.flatV k⟫_ℝ) * (t * ⟪q, φ.flatW k⟫_ℝ) :=
    mul_nonneg (mul_nonneg ht hqv.le) (mul_nonneg ht hqw.le)
  field_simp
  nlinarith

end ParetoPeeling
