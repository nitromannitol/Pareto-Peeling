import ParetoPeeling.Steps.Corrected.GeneralPathwiseComparison
import ParetoPeeling.Steps.Corrected.GeneralLowerMember

/-! # Comparison of the upper half-relaxed limit -/

open Set Filter
open scoped InnerProductSpace

namespace ParetoPeeling

/-- The exposed-cone comparison applies directly to a finite upper
half-relaxed limit, including comparison with every member of the
finite-witness supersolution class. -/
theorem upperHalfRelaxedLimit_le_generalSupersolution {φ : PlanarNorm}
    {U : Set Plane} {f b : Plane → ℝ} {u : ℕ → Plane → ℝ} {C : ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hf : ContinuousOn f U)
    (hfpos : ∀ x ∈ U, 0 < f x)
    (hnonneg : ∀ n, 1 ≤ n → ∀ x, 0 ≤ u n x)
    (hC : ∀ x, upperHalfRelaxedLimit u x ≤ (C : EReal))
    (hzero : ∀ x ∉ U, upperHalfRelaxedLimit u x = 0)
    (hb : IsGeneralPeelingSupersolution φ U f b)
    (hexposed : ∀ x ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x →
      TouchesFromAboveEReal ψ (upperHalfRelaxedLimit u) x → ∀ p ∈ φ.cornerSet,
        0 < ⟪gradient ψ x, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x, φ.flatW p⟫_ℝ →
        BackwardConeDrop φ (upperHalfRelaxedLimit u) x p →
        ⟪gradient ψ x, φ.flatV p⟫_ℝ * ⟪gradient ψ x, φ.flatW p⟫_ℝ ≤
          cross (φ.flatW p) (φ.flatV p) * f x) :
    ∀ x, (upperHalfRelaxedLimit u x).toReal ≤ b x := by
  have hlow : ∀ x, (0 : EReal) ≤ upperHalfRelaxedLimit u x := fun x =>
    (le_lowerHalfRelaxedLimit_of_le (fun n hn y => EReal.coe_nonneg.mpr (hnonneg n hn y)) x).trans
      (lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x)
  have hco : ∀ x, (((upperHalfRelaxedLimit u x).toReal : ℝ) : EReal) =
      upperHalfRelaxedLimit u x := fun x =>
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hC x))
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hlow x))
  have hfun : (fun x => (((upperHalfRelaxedLimit u x).toReal : ℝ) : EReal)) =
      upperHalfRelaxedLimit u := funext hco
  have husc : UpperSemicontinuous (fun x => (upperHalfRelaxedLimit u x).toReal) := by
    apply upperSemicontinuousOn_univ_iff.mp
    apply upperSemicontinuousOn_coe_ereal_iff.mp
    rw [hfun]
    exact (upperSemicontinuous_upperHalfRelaxedLimit u).upperSemicontinuousOn _
  obtain ⟨⟨B, hB⟩, hb0, hlsc, _, hsuper, hfw⟩ := hb
  apply exposedCone_comparison (A := C) hU hUb hf hfpos husc ?_ ?_ hb0 hB hlsc hfw hsuper ?_
  · intro x hx
    rw [hzero x hx]
    rfl
  · intro x
    apply EReal.coe_le_coe_iff.mp
    rw [hco]
    exact hC x
  · intro x hx ψ hψ ht p hp hv hw hdrop
    apply hexposed x hx ψ hψ ?_ p hp hv hw ?_
    · rw [← hfun]
      exact touchesFromAboveEReal_coe_iff.2 ht
    · simpa only [hfun] using hdrop

end ParetoPeeling
