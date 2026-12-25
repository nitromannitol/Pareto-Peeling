import ParetoPeeling.Steps.Corrected.GeneralIdentificationWitness
import ParetoPeeling.Steps.Sec1.Thm11
import ParetoPeeling.Proofs.Sec1.LevelSet

/-! # Zero-extended quasiconcave Dirichlet solutions -/

open Set

namespace ParetoPeeling

/-- A Dirichlet solution with convex positive superlevels has a zero extension
in the finite-witness supersolution class. -/
theorem generalSupersolution_indicator_of_convex_superlevels {φ : PlanarNorm}
    {U : Set Plane} {f w : Plane → ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hf : IsAdmissibleDensity U f)
    (hw : IsViscositySolutionDirichlet φ.effHamiltonian f U w)
    (hconv : ∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) :
    IsGeneralPeelingSupersolution φ U f (U.indicator w) := by
  classical
  have hcont : Continuous (U.indicator w) := continuous_indicator hw.2.2 hw.1
  have hpos : ∀ x ∈ U, 0 < w x := fun x hx =>
    LevelSet.pos_of_isViscositySolutionDirichlet hU hUb hf.2.1 hw hx
  have hnonneg : ∀ x, 0 ≤ U.indicator w x := by
    intro x
    by_cases hx : x ∈ U
    · simpa [indicator_of_mem hx] using (hpos x hx).le
    · simp [indicator_of_notMem hx]
  have hsets : ∀ t : ℝ, 0 < t → {x | t ≤ U.indicator w x} =
      {x ∈ closure U | t ≤ w x} := by
    intro t ht
    ext x
    constructor
    · intro hx
      by_cases hxU : x ∈ U
      · exact ⟨subset_closure hxU, by simpa [indicator_of_mem hxU] using hx⟩
      · simp [indicator_of_notMem hxU] at hx
        linarith
    · rintro ⟨hxK, hxw⟩
      have hxU : x ∈ U := by
        by_contra hn
        have hz := hw.2.2 x (by rw [hU.frontier_eq]; exact ⟨hxK, hn⟩)
        linarith
      simpa [indicator_of_mem hxU] using hxw
  have hbounded : BddAbove (w '' closure U) := (hUb.isCompact_closure.image_of_continuousOn hw.1).bddAbove
  obtain ⟨B, hB⟩ := hbounded
  refine ⟨⟨max B 0, ?_⟩, hnonneg, hcont.lowerSemicontinuous, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hB ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
    · simp [indicator_of_notMem hx]
  · intro x hx
    exact indicator_of_notMem hx w
  · apply IsViscositySupersolution.congr hU hw.2.1.2.2
    · intro x hx
      simp [indicator_of_mem hx]
    · exact hcont.lowerSemicontinuous.lowerSemicontinuousOn _
  · apply hasFiniteWitnessProperty_of_convex_positive_superlevels φ _ hnonneg
    intro t ht
    rw [hsets t ht]
    exact hconv t ht

end ParetoPeeling
