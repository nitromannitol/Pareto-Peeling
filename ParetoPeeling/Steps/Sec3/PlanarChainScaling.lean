import ParetoPeeling.Steps.Sec3.PlanarChainConcentration

/-! # Scaling planar chains

Positive scalar multiplication preserves the coordinatewise chain order and
carries the unit square to a square of the corresponding side length.
-/

open Set

namespace ParetoPeeling

/-- Positive scalar multiplication preserves the planar longest-chain length. -/
theorem longestChain_smul_image {c : ℝ} (hc : 0 < c) (A : Set Plane) :
    longestChain ((fun x : Plane => c • x) '' A) = longestChain A := by
  let e : CompLE ↪r CompLE :=
    { toFun := fun x => c • x
      inj' := smul_right_injective Plane hc.ne'
      map_rel_iff' := by
        intro x y
        change (c * x 0 ≤ c * y 0 ∧ c * x 1 ≤ c * y 1) ↔
          (x 0 ≤ y 0 ∧ x 1 ≤ y 1)
        simp only [mul_le_mul_iff_of_pos_left hc] }
  rw [longestChain_eq_chainHeight, longestChain_eq_chainHeight]
  exact Set.chainHeight_eq_of_relEmbedding A e

/-- Scaling the unit square by a positive factor gives the square with that
side length. -/
theorem smul_unitSquare_image {c : ℝ} (hc : 0 < c) :
    (fun x : Plane => c • x) '' rect 0 (pt 1 1) = rect 0 (pt c c) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [rect, PiLp.zero_apply, pt_zero, pt_one, Set.mem_setOf_eq] at hx ⊢
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor
    · exact mul_nonneg hc.le hx.1
    constructor
    · nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx.2.1)]
    constructor
    · exact mul_nonneg hc.le hx.2.2.1
    · nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hx.2.2.2)]
  · intro hz
    have hz' : 0 ≤ z 0 ∧ z 0 ≤ c ∧ 0 ≤ z 1 ∧ z 1 ≤ c := by
      simpa only [rect, PiLp.zero_apply, pt_zero, pt_one, Set.mem_setOf_eq] using hz
    have heq : c • (c⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    refine ⟨c⁻¹ • z, ?_, heq⟩
    simp only [rect, PiLp.zero_apply, pt_zero, pt_one, Set.mem_setOf_eq,
      PiLp.smul_apply, smul_eq_mul]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hc.le) hz'.1
    constructor
    · have h := (div_le_one hc).2 hz'.2.1
      simpa only [div_eq_mul_inv, mul_comm] using h
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hc.le) hz'.2.2.1
    · have h := (div_le_one hc).2 hz'.2.2.2
      simpa only [div_eq_mul_inv, mul_comm] using h

/-- Scaling a configuration and the unit square together preserves its
longest-chain length. -/
theorem longestChain_smul_unitSquare {c : ℝ} (hc : 0 < c) (A : Set Plane) :
    longestChain ((fun x : Plane => c • x) '' A ∩ rect 0 (pt c c)) =
      longestChain (A ∩ rect 0 (pt 1 1)) := by
  rw [← smul_unitSquare_image hc, ← Set.image_inter (smul_right_injective Plane hc.ne'),
    longestChain_smul_image hc]

end ParetoPeeling
