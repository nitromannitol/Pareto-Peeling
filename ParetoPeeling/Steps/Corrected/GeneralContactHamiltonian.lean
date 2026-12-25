import ParetoPeeling.Steps.Corrected.GeneralSimultaneousTranslation
import ParetoPeeling.Steps.Corrected.GeneralDoubledTests
import ParetoPeeling.Proofs.Sec4.Comparison

/-! # The upper Hamiltonian at a doubled contact -/

open Set
open scoped InnerProductSpace

namespace ParetoPeeling

/-- At a doubled maximum, the exposed-cone inequalities imply the full upper
Hamiltonian bound at the contact, because the finite-witness function forces
the cone drops required for each positively oriented cone. -/
theorem doubled_maximum_upper_hamiltonian {φ : PlanarNorm} {a b ψ : Plane → ℝ}
    {x y : Plane} {lam κ c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (hmax : ∀ x' y' : Plane,
      a x' - lam * b y' - κ * ‖x' - y'‖ ^ 2 ≤
        a x - lam * b y - κ * ‖x - y‖ ^ 2)
    (hfw : HasFiniteWitnessProperty φ b) (hb : DifferentiableAt ℝ b y)
    (hgrad : gradient ψ x = lam • gradient b y)
    (hexposed : ∀ p ∈ φ.cornerSet,
      0 < ⟪gradient ψ x, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x, φ.flatW p⟫_ℝ →
      BackwardConeDrop φ (fun z => (a z : EReal)) x p →
      ⟪gradient ψ x, φ.flatV p⟫_ℝ * ⟪gradient ψ x, φ.flatW p⟫_ℝ ≤
        cross (φ.flatW p) (φ.flatV p) * c) :
    φ.effHamiltonian (gradient ψ x) ≤ c := by
  have hcore : ∀ p ∈ φ.cornerSet,
      0 < ⟪gradient ψ x, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x, φ.flatW p⟫_ℝ →
      ⟪gradient ψ x, φ.flatV p⟫_ℝ * ⟪gradient ψ x, φ.flatW p⟫_ℝ ≤
        cross (φ.flatW p) (φ.flatV p) * c := by
    intro p hp hv hw
    have hv' : 0 < ⟪gradient b y, φ.flatV p⟫_ℝ := by
      rw [hgrad, real_inner_smul_left] at hv
      exact pos_of_mul_pos_right hv hlam.le
    have hw' : 0 < ⟪gradient b y, φ.flatW p⟫_ℝ := by
      rw [hgrad, real_inner_smul_left] at hw
      exact pos_of_mul_pos_right hw hlam.le
    exact hexposed p hp hv hw (backwardConeDrop_of_doubled_maximum hlam hmax hfw hp hb hw' hv')
  refine Prop43Conditional.effHamiltonian_le_of_forall hc fun p hp => ?_
  have hcross := ConeReduction.cross_flatW_flatV_pos hp
  have hcr : |cross (φ.flatV p) (φ.flatW p)| = cross (φ.flatW p) (φ.flatV p) := by
    rw [show cross (φ.flatV p) (φ.flatW p) = -cross (φ.flatW p) (φ.flatV p) by unfold cross; ring,
      abs_neg, abs_of_pos hcross]
  rw [hcr, div_le_iff₀ hcross]
  rcases le_or_gt (⟪gradient ψ x, φ.flatV p⟫_ℝ * ⟪gradient ψ x, φ.flatW p⟫_ℝ) 0 with h0 | h0
  · nlinarith
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h0 with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · simpa [mul_comm] using hcore p hp hα hβ
    · have hnp := PlanarNorm.neg_mem_cornerSet_iff.2 hp
      obtain ⟨hwn, hvn⟩ := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) p
      have h1 := hcore (-p) hnp (by rw [hvn, inner_neg_right]; linarith)
        (by rw [hwn, inner_neg_right]; linarith)
      rw [hvn, hwn, inner_neg_right, inner_neg_right, neg_mul_neg,
        show cross (-φ.flatW p) (-φ.flatV p) = cross (φ.flatW p) (φ.flatV p) by simp [cross]] at h1
      simpa [mul_comm] using h1

end ParetoPeeling
