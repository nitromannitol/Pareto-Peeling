import ParetoPeeling.Proofs.Sec2.Duality

/-! # Positive Hamiltonian terms and outward flat cones -/

open scoped InnerProductSpace

namespace ParetoPeeling

/-- Every positive effective Hamiltonian is attained by a flat cone whose two
outward generators have strictly positive pairing with the covector. -/
theorem exists_positive_corner_attaining_hamiltonian (φ : PlanarNorm) {ξ : Plane}
    (hξ : 0 < φ.effHamiltonian ξ) :
    ∃ p ∈ φ.cornerSet, 0 < ⟪ξ, φ.flatW p⟫_ℝ ∧ 0 < ⟪ξ, φ.flatV p⟫_ℝ ∧
      φ.effHamiltonian ξ =
        (⟪ξ, φ.flatW p⟫_ℝ * ⟪ξ, φ.flatV p⟫_ℝ) /
          cross (φ.flatW p) (φ.flatV p) := by
  have hcoe := φ.effHamiltonianE_eq_coe (prop26 φ).1 ξ
  have hE : 0 < φ.effHamiltonianE ξ := by rw [hcoe]; exact EReal.coe_pos.mpr hξ
  obtain ⟨p, hp, hpdual, hpval⟩ :=
    prop26AttainedStep_of_prop24 (prop24NoncoercivePartOne_of_prop24 prop24) φ ξ hE
  have hterm : φ.effHamiltonian ξ = φ.cornerTerm p ξ := by
    rw [hcoe, EReal.coe_eq_coe_iff] at hpval
    exact hpval
  have hnp := PlanarNorm.neg_mem_cornerSet_iff.mpr hp
  obtain ⟨hw, hv⟩ := PlanarNorm.flatW_neg_and_flatV_neg (φ := φ) p
  have hpos := (φ.isFlatConeBasis_flatW_flatV hp).2.2.1
  have hcross : |cross (φ.flatV p) (φ.flatW p)| = cross (φ.flatW p) (φ.flatV p) := by
    rw [cross_comm, abs_neg, abs_of_pos hpos]
  have hprod : 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ := by
    have h := hξ
    rw [hterm, PlanarNorm.cornerTerm, hcross, div_pos_iff_of_pos_right hpos] at h
    exact h
  obtain ⟨hw0, hv0⟩ := PlanarNorm.inner_nonpos_of_mem_flatDualCone hpdual
  have hwneg : ⟪ξ, φ.flatW p⟫_ℝ < 0 := by nlinarith
  have hvneg : ⟪ξ, φ.flatV p⟫_ℝ < 0 := by nlinarith
  refine ⟨-p, hnp, ?_, ?_, ?_⟩
  · rw [hw, inner_neg_right]; linarith
  · rw [hv, inner_neg_right]; linarith
  · rw [hw, hv, inner_neg_right, inner_neg_right, neg_mul_neg,
      cross_neg_left, cross_neg_right, neg_neg, hterm, PlanarNorm.cornerTerm, hcross]
    ring

end ParetoPeeling
