import ParetoPeeling.Steps.Sec7.Prop73
import ParetoPeeling.Proofs.Sec7.Cones
import ParetoPeeling.Proofs.Sec2.Duality

/-! # Proposition 7.3 (`prop:special-pareto`)

Proofs of the steps stated in `ParetoPeeling.Steps.Sec7.Prop73` and of Proposition 7.3
(proof in Section 7.8):

* `prop73ExtremeUnitStep`: `ℰ ⊆ {φ = 1}` (a point `q` with `φ(q) < 1` lies in the open segment `(0, q / φ(q))`);
* `prop73RotatedQuadrantStep`: `𝒬_p ⊆ Q_•(q') ⟹ Q_{•'}(q') ⊆ Q_p`, from the description
  `Q_p = {x | v_p × x ≤ 0, w_p × x ≥ 0}` (`PlanarNorm.flatCone_eq_setOf_cross`) and the frame identity
  `⟨a, q⟩⟨b, q^⊥⟩ - ⟨a, q^⊥⟩⟨b, q⟩ = |q|² (a × b)` (`inner_mul_inner_perp_sub`);
* `prop73 : Thm21DurierStmt → Prop73SpecialParetoStmt`: Corollary 2.1 enters through Theorem 2.1 (cited:
  Durier-Michelot 1986, Durier 1987) and Proposition 2.3 (`cor21_of_thm21 hdur prop23`); Propositions 7.4-7.6 and
  Lemmas 7.8-7.9 are the unconditional `prop74`, `prop75`, `prop76`, `lemma78`, `lemma79`;
* `PlanarNorm.IsSpecialParetoChoice.mem_interior_paretoHull`: the conclusion at a base point `x` instead of `0`,
  as consumed in the proofs of Lemmas 7.6 and 7.7.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

/-- Every extreme point of `{φ ≤ 1}` satisfies `φ(q) = 1`: if
`φ(q) < 1`, then `q ≠ 0` (`0 ∉ ℰ`) and `q = (1 - φ(q)) • 0 + φ(q) • (φ(q)⁻¹ q)` lies in the open segment between
the points `0` and `φ(q)⁻¹ q` of the ball, so `q` is not extreme. -/
theorem prop73ExtremeUnitStep : Prop73ExtremeUnitStep := by
  intro φ q hq
  have hq0 : q ≠ 0 := fun h => zero_notMem_extremeSet φ (h ▸ hq)
  rw [PlanarNorm.extremeSet, mem_extremePoints] at hq
  have hle : φ q ≤ 1 := hq.1
  have hpos : 0 < φ q := lt_of_le_of_ne (apply_nonneg φ.toSeminorm q)
    (fun h => hq0 (φ.eq_zero_of_map_eq_zero h.symm))
  by_contra hne
  have hlt : φ q < 1 := lt_of_le_of_ne hle hne
  have hy : φ ((φ q)⁻¹ • q) = 1 := PlanarNorm.apply_inv_smul_self (φ := φ) hq0
  have hseg : q ∈ openSegment ℝ 0 ((φ q)⁻¹ • q) :=
    ⟨1 - φ q, φ q, by linarith, hpos, by ring, by
      rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
  have h0 := (hq.2 0 (by simp) ((φ q)⁻¹ • q) (by simp [hy]) hseg).1
  exact hq0 h0.symm

/-- If the frame coordinates of `v_p`, `w_p` and `x` with respect to `{q, q^⊥}` satisfy
`⟨v_p, q⟩⟨x, q^⊥⟩ - ⟨v_p, q^⊥⟩⟨x, q⟩ ≤ 0 ≤ ⟨w_p, q⟩⟨x, q^⊥⟩ - ⟨w_p, q^⊥⟩⟨x, q⟩`, then `x ∈ Q_p`
(eq. `eq:coordinates`): these are `|q|² (v_p × x) ≤ 0` and
`|q|² (w_p × x) ≥ 0`. -/
lemma mem_flatCone_of_frame {φ : PlanarNorm} {p q x : Plane} (hp : p ∈ φ.cornerSet) (hq : q ≠ 0)
    (hv : ⟪φ.flatV p, q⟫_ℝ * ⟪x, perp q⟫_ℝ - ⟪φ.flatV p, perp q⟫_ℝ * ⟪x, q⟫_ℝ ≤ 0)
    (hw : 0 ≤ ⟪φ.flatW p, q⟫_ℝ * ⟪x, perp q⟫_ℝ - ⟪φ.flatW p, perp q⟫_ℝ * ⟪x, q⟫_ℝ) :
    x ∈ φ.flatCone p := by
  have hqq : 0 < ⟪q, q⟫_ℝ := real_inner_self_pos.mpr hq
  rw [inner_mul_inner_perp_sub] at hv hw
  rw [PlanarNorm.flatCone_eq_setOf_cross (φ := φ) hp]
  exact ⟨le_of_not_gt fun hc => absurd hv (not_le.mpr (mul_pos hqq hc)),
    le_of_not_gt fun hc => absurd hw (not_le.mpr (mul_neg_of_pos_of_neg hqq hc))⟩

/-- **Step of Proposition 7.3**: `𝒬_p ⊆ Q_•(q')` gives the signs
of the frame coordinates of `v_p, -w_p ∈ 𝒬_p` (eq. `eq:planar_thing`), and those of `x ∈ Q_{•'}(q')` then give
`v_p × x ≤ 0 ≤ w_p × x`, i.e. `x ∈ Q_p` (eq. `eq:coordinates`). -/
theorem prop73RotatedQuadrantStep : Prop73RotatedQuadrantStep := by
  intro φ p hp q hq
  have hB := PlanarNorm.isFlatConeBasis_flatW_flatV (φ := φ) hp
  have hvm := hB.v_mem
  have hwm := hB.neg_w_mem
  refine ⟨fun hsub x hx => ?_, fun hsub x hx => ?_, fun hsub x hx => ?_, fun hsub x hx => ?_⟩ <;>
  · have hv := hsub hvm
    have hw := hsub hwm
    simp only [quadrantPlusPlus, quadrantMinusPlus, quadrantPlusMinus, quadrantMinusMinus,
      Set.mem_setOf_eq, inner_neg_left] at hv hw hx
    obtain ⟨hv₁, hv₂⟩ := hv
    obtain ⟨hw₁, hw₂⟩ := hw
    obtain ⟨hx₁, hx₂⟩ := hx
    exact mem_flatCone_of_frame hp hq (by nlinarith) (by nlinarith)

/-- **Proposition 7.3** (`prop:special-pareto`), from Theorem 2.1
(cited: Durier-Michelot 1986, Durier 1987), which enters through Corollary 2.1. -/
theorem prop73 (hdur : Thm21DurierStmt) : Prop73SpecialParetoStmt :=
  prop73_of_steps (cor21_of_thm21 hdur prop23) prop74 prop75 prop76 lemma78 lemma79 prop73ExtremeUnitStep
    prop73RotatedQuadrantStep

/-- The conclusion of Proposition 7.3 at a base point `x`, the form used in the proofs of Lemma 7.6
 and Lemma 7.7: if `(ζ, R̄)` has the property
of Proposition 7.3 (`PlanarNorm.IsSpecialParetoChoice`), `q ∈ ℰ̃`, `q' ∈ B(q, R̄(q)) ∩ ℰ̃`,
`x^{+,+} ∈ x + A_{ζ(q)}(q) ∩ int(Q_{+,+}(q'))`, `x^{-,+} ∈ x + A_{ζ(q)}(q) ∩ int(Q_{-,+}(q'))`,
`x^{+,-} ∈ x + int(Q_{+,-}(q'))` and `x^{-,-} ∈ x + int(Q_{-,-}(q'))`, then
`x ∈ int(𝒫({x^{+,+}, x^{-,+}, x^{+,-}, x^{-,-}}))` (translation covariance of `𝒫`, `paretoHull_vadd`). -/
theorem PlanarNorm.IsSpecialParetoChoice.mem_interior_paretoHull {φ : PlanarNorm} {ζ R : Plane → ℝ}
    (h : φ.IsSpecialParetoChoice ζ R) {q q' : Plane} (hq : q ∈ φ.offFacetExtremeSet)
    (hq' : q' ∈ Metric.closedBall q (R q) ∩ φ.offFacetExtremeSet) {x xPP xMP xPM xMM : Plane}
    (hPP : xPP - x ∈ conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q'))
    (hMP : xMP - x ∈ conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q'))
    (hPM : xPM - x ∈ interior (quadrantPlusMinus q'))
    (hMM : xMM - x ∈ interior (quadrantMinusMinus q')) :
    x ∈ interior (paretoHull φ {xPP, xMP, xPM, xMM}) := by
  have h0 := h q hq q' hq' _ _ _ _ hPP hMP hPM hMM
  have hS : ({xPP - x, xMP - x, xPM - x, xMM - x} : Set Plane) = (-x) +ᵥ {xPP, xMP, xPM, xMM} := by
    simp only [Set.vadd_set_insert, Set.vadd_set_singleton, vadd_eq_add, sub_eq_neg_add]
  rw [hS, paretoHull_vadd, interior_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
    add_zero] at h0
  exact h0

end ParetoPeeling
