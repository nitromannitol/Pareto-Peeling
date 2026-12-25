import ParetoPeeling.Steps.Corrected.GeneralRelaxedComparison

/-! # Pathwise least supersolution and uniform convergence -/

open Set Filter
open scoped InnerProductSpace

namespace ParetoPeeling

/-- If the two half-relaxed limits have the stated bounds and boundary
behavior, the lower limit is the least finite-witness supersolution and the
sequence converges uniformly on every compact set. -/
theorem general_pathwise_limit {φ : PlanarNorm} {U : Set Plane}
    {f : Plane → ℝ} {u : ℕ → Plane → ℝ} {C : ℝ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hf : ContinuousOn f U)
    (hfpos : ∀ x ∈ U, 0 < f x)
    (hnonneg : ∀ n, 1 ≤ n → ∀ x, 0 ≤ u n x)
    (hC : ∀ x, upperHalfRelaxedLimit u x ≤ (C : EReal))
    (hzero : ∀ x ∉ U, upperHalfRelaxedLimit u x = 0)
    (hmember : IsGeneralPeelingSupersolution φ U f
      (fun x => (lowerHalfRelaxedLimit u x).toReal))
    (hexposed : ∀ x ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x →
      TouchesFromAboveEReal ψ (upperHalfRelaxedLimit u) x → ∀ p ∈ φ.cornerSet,
        0 < ⟪gradient ψ x, φ.flatV p⟫_ℝ → 0 < ⟪gradient ψ x, φ.flatW p⟫_ℝ →
        BackwardConeDrop φ (upperHalfRelaxedLimit u) x p →
        ⟪gradient ψ x, φ.flatV p⟫_ℝ * ⟪gradient ψ x, φ.flatW p⟫_ℝ ≤
          cross (φ.flatW p) (φ.flatV p) * f x) :
    let V := fun x => (lowerHalfRelaxedLimit u x).toReal
    (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧
      ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn u V atTop K := by
  dsimp only
  have hlow : ∀ x, (0 : EReal) ≤ lowerHalfRelaxedLimit u x :=
    le_lowerHalfRelaxedLimit_of_le (fun n hn y => EReal.coe_nonneg.mpr (hnonneg n hn y))
  have hlu := lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u
  have hlco : ∀ x, (((lowerHalfRelaxedLimit u x).toReal : ℝ) : EReal) =
      lowerHalfRelaxedLimit u x := fun x =>
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) ((hlu x).trans (hC x)))
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hlow x))
  have huco : ∀ x, (((upperHalfRelaxedLimit u x).toReal : ℝ) : EReal) =
      upperHalfRelaxedLimit u x := fun x =>
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hC x))
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot ((hlow x).trans (hlu x)))
  have hle : ∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x,
      (lowerHalfRelaxedLimit u x).toReal ≤ b x := by
    intro b hb x
    have h := upperHalfRelaxedLimit_le_generalSupersolution hU hUb hf hfpos hnonneg hC hzero hb hexposed x
    have h' : (lowerHalfRelaxedLimit u x).toReal ≤ (upperHalfRelaxedLimit u x).toReal :=
      EReal.coe_le_coe_iff.mp (by rw [hlco, huco]; exact hlu x)
    exact h'.trans h
  have hup : ∀ x, upperHalfRelaxedLimit u x =
      ((lowerHalfRelaxedLimit u x).toReal : EReal) := by
    intro x
    have h := upperHalfRelaxedLimit_le_generalSupersolution hU hUb hf hfpos hnonneg hC hzero hmember hexposed x
    have heq : upperHalfRelaxedLimit u x = lowerHalfRelaxedLimit u x := by
      apply le_antisymm _ (hlu x)
      rw [← huco, ← hlco]
      exact EReal.coe_le_coe_iff.mpr h
    exact heq.trans (hlco x).symm
  refine ⟨hle, ?_, ?_⟩
  · exact continuousOn_univ.mp (continuousOn_of_halfRelaxedLimit_eq
      (fun x _ => hup x) (fun x _ => (hlco x).symm))
  · intro K hK
    exact tendstoUniformlyOn_of_halfRelaxedLimit_eq hK
      (fun x _ => hup x) (fun x _ => (hlco x).symm)

end ParetoPeeling
