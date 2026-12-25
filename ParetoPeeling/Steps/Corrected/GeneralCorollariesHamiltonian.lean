import ParetoPeeling.Steps.Corrected.GeneralCorollariesDifferentiable
import ParetoPeeling.Proofs.Sec4.Prop43Refutation
import ParetoPeeling.Proofs.Sec4.Lemma43Printed

/-! # The effective Hamiltonian in mass coordinates -/
open Set
open scoped InnerProductSpace
namespace ParetoPeeling
open Lemma23Counterexample (ellOne ellOne_apply)
open Prop43Refutation

/-- The flat-cone basis at the northeast corner of the dual ℓ¹ ball. -/
lemma ellOne_basis_ne : ellOne.IsFlatConeBasis (pt 1 1) (pt 0 (-1)) (pt 1 0) := by
  refine ⟨?_, norm_pt_one_zero, by simp [cross], ?_⟩
  · have h : (pt 0 (-1) : Plane) = -pt 0 1 := by ext i; fin_cases i <;> simp
    rw [h, norm_neg, norm_pt_zero_one]
  · ext x
    show (⟪x, (pt 1 1 : Plane)⟫_ℝ = ellOne x) ↔ _
    rw [inner_eq_coord, ellOne_apply]
    simp only [pt_zero, pt_one, mul_one]
    constructor
    · intro h
      have h0 : 0 ≤ x 0 := by
        by_contra hn
        have hn : x 0 < 0 := lt_of_not_ge hn
        rw [abs_of_neg hn] at h
        linarith [le_abs_self (x 1)]
      have h1 : 0 ≤ x 1 := by
        by_contra hn
        have hn : x 1 < 0 := lt_of_not_ge hn
        rw [abs_of_neg hn] at h
        linarith [le_abs_self (x 0)]
      refine ⟨x 0, x 1, h0, h1, ?_⟩
      refine plane_ext_iff.2 ⟨?_, ?_⟩ <;>
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one] <;> ring
    · rintro ⟨c, d, hc, hd, rfl⟩
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt_zero, pt_one,
        mul_zero, mul_one, mul_neg, sub_zero, sub_neg_eq_add, abs_of_nonneg hc]
      simp only [zero_add, abs_of_nonneg hd]

lemma ellOne_flat_ne : ellOne.flatW (pt 1 1) = pt 0 (-1) ∧
    ellOne.flatV (pt 1 1) = pt 1 0 :=
  ellOne_basis_ne.unique (PlanarNorm.isFlatConeBasis_flatW_flatV_of_exists ⟨_, _, ellOne_basis_ne⟩)

/-- Every flat-cone term of the ℓ¹ Hamiltonian has the same absolute value. -/
lemma ellOne_flat_term_abs (ξ p : Plane) (hp : p ∈ ellOne.cornerSet) :
    abs (⟪ξ, ellOne.flatV p⟫_ℝ * ⟪ξ, ellOne.flatW p⟫_ℝ /
      |cross (ellOne.flatV p) (ellOne.flatW p)|) = |ξ 0 * ξ 1| := by
  have hne := ellOne_flat_ne
  have hur := flatW_flatV_cornerUR
  have hnne := ellOne.flatW_neg_and_flatV_neg (pt 1 1)
  have hnur := ellOne.flatW_neg_and_flatV_neg cornerUR
  have hnegne : -(pt 1 1 : Plane) = pt (-1) (-1) := by ext i; fin_cases i <;> simp
  have hnegur : -cornerUR = pt 1 (-1) := by ext i; fin_cases i <;> simp [cornerUR]
  rw [hnegne, hne.1, hne.2] at hnne
  rw [hnegur, hur.1, hur.2] at hnur
  have hh := Lemma43Printed.cornerSet_ellOne_subset hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with rfl | rfl | rfl | rfl
  all_goals simp_all [cornerUR, inner_eq_coord, cross, abs_mul, mul_comm]

/-- For ℓ¹, the effective Hamiltonian is the absolute product of the two
coordinate derivatives. -/
theorem ellOne_effHamiltonian (ξ : Plane) : ellOne.effHamiltonian ξ = |ξ 0 * ξ 1| := by
  have htop := (prop26 ellOne).1 ξ
  have hbot : ellOne.effHamiltonianE ξ ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot (ellOne.zero_le_effHamiltonianE ξ)
  have hupper : ellOne.effHamiltonianE ξ ≤ ((|ξ 0 * ξ 1| : ℝ) : EReal) := by
    rw [PlanarNorm.effHamiltonianE]
    refine max_le ?_ (EReal.coe_nonneg.mpr (abs_nonneg (ξ 0 * ξ 1)))
    refine iSup_le fun p => iSup_le fun hp => ?_
    apply EReal.coe_le_coe_iff.mpr
    calc _ ≤ abs (⟪ξ, ellOne.flatV p⟫_ℝ * ⟪ξ, ellOne.flatW p⟫_ℝ /
          |cross (ellOne.flatV p) (ellOne.flatW p)|) := le_abs_self _
      _ = _ := ellOne_flat_term_abs ξ p hp
  have hne := ellOne_flat_ne
  have hnegterm : ((-(ξ 0 * ξ 1) : ℝ) : EReal) ≤ ellOne.effHamiltonianE ξ := by
    rw [PlanarNorm.effHamiltonianE]
    refine le_max_of_le_left (le_iSup₂_of_le (pt 1 1)
      (Lemma43Printed.mem_cornerSet_ellOne (by norm_num) (by norm_num)) ?_)
    apply EReal.coe_le_coe_iff.mpr
    simp [hne.1, hne.2, inner_eq_coord, cross]
  have hposterm : ((ξ 0 * ξ 1 : ℝ) : EReal) ≤ ellOne.effHamiltonianE ξ := by
    have h := prop43RefHamiltonianStep_holds ξ
    rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_le_coe_iff.mpr h
  have hlower : ((|ξ 0 * ξ 1| : ℝ) : EReal) ≤ ellOne.effHamiltonianE ξ := by
    rcases le_total 0 (ξ 0 * ξ 1) with h | h
    · rw [abs_of_nonneg h]; exact hposterm
    · rw [abs_of_nonpos h]; exact hnegterm
  have heq := le_antisymm hupper hlower
  have hc := congrArg EReal.toReal heq
  rw [EReal.toReal_coe] at hc
  exact hc

/-- Positive diagonal changes of coordinates scale the effective Hamiltonian
by the product of their derivatives. -/
theorem ellOne_effHamiltonian_diagonal (ξ : Plane) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ellOne.effHamiltonian (pt (a * ξ 0) (b * ξ 1)) =
      a * b * ellOne.effHamiltonian ξ := by
  rw [ellOne_effHamiltonian, ellOne_effHamiltonian]
  simp only [pt_zero, pt_one, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  ring

end ParetoPeeling
