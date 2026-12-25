import ParetoPeeling.Steps.Corrected.GeneralRelaxedWitness
import ParetoPeeling.Steps.Corrected.GeneralFiniteWitness

/-! # Membership of the lower half-relaxed limit -/

open Set Filter

namespace ParetoPeeling

/-- The pathwise lower half-relaxed limit belongs to the finite-witness
supersolution class when its standard bounds and boundary condition hold. -/
theorem lowerHalfRelaxedLimit_isGeneralPeelingSupersolution
    (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (u : ℕ → Plane → ℝ) (C : ℝ)
    (hnonneg : ∀ n, 1 ≤ n → ∀ x, 0 ≤ u n x)
    (hupper : ∀ x, upperHalfRelaxedLimit u x ≤ (C : EReal))
    (hzero : ∀ x ∉ U, lowerHalfRelaxedLimit u x = 0)
    (hsuper : IsViscositySupersolutionEReal φ.effHamiltonian f U (lowerHalfRelaxedLimit u))
    (hwitness : ∀ᶠ n in atTop, HasFiniteWitnessProperty φ (u n)) :
    IsGeneralPeelingSupersolution φ U f (fun x => (lowerHalfRelaxedLimit u x).toReal) := by
  have hlow0 : ∀ x, (0 : EReal) ≤ lowerHalfRelaxedLimit u x :=
    le_lowerHalfRelaxedLimit_of_le fun n hn y => EReal.coe_nonneg.2 (hnonneg n hn y)
  have hlower : ∀ x, lowerHalfRelaxedLimit u x ≤ (C : EReal) :=
    fun x => (lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u x).trans (hupper x)
  have hv : ∀ x, (((lowerHalfRelaxedLimit u x).toReal : ℝ) : EReal) = lowerHalfRelaxedLimit u x :=
    fun x => EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hlower x))
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hlow0 x))
  have hvfun : (fun x => (((lowerHalfRelaxedLimit u x).toReal : ℝ) : EReal)) =
      lowerHalfRelaxedLimit u := funext hv
  refine ⟨⟨C, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact EReal.coe_le_coe_iff.mp (by rw [hv x]; exact hlower x)
  · intro x
    exact EReal.coe_nonneg.mp (by rw [hv x]; exact hlow0 x)
  · have h : LowerSemicontinuousOn (fun x => (lowerHalfRelaxedLimit u x).toReal) univ :=
      lowerSemicontinuousOn_coe_ereal_iff.mp (by
        rw [hvfun]; exact (lowerSemicontinuous_lowerHalfRelaxedLimit u).lowerSemicontinuousOn _)
    exact lowerSemicontinuousOn_univ_iff.mp h
  · intro x hx
    change (lowerHalfRelaxedLimit u x).toReal = 0
    rw [hzero x hx]
    rfl
  · apply isViscositySupersolutionEReal_coe_iff.mp
    rw [hvfun]
    exact hsuper
  · exact lowerHalfRelaxedLimit_hasFiniteWitnessProperty φ u _ hv hwitness

end ParetoPeeling
