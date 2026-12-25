import ParetoPeeling.Steps.Corrected.GeneralAlmostSure
import ParetoPeeling.Proofs.Sec1.Realization
import ParetoPeeling.Proofs.Sec1.LevelSet

/-! # General form of the Pareto peeling limit -/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- The corrected general Pareto peeling limit, characterized as the least
finite-witness viscosity supersolution. -/
theorem thm11General (hI : LongestChainBoxInput) : Thm11GeneralStmt.{u} := by
  intro φ U f hφ hU hUb hPE hcomp hf
  obtain ⟨Ω₀, _, P₀, _, X₀, hX₀⟩ := thm11PoissonRealizationStep.{u} U f hU hUb hf
  haveI : (ae P₀).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P₀)
  obtain ⟨ω₀, hmem, hleast, hcont, _⟩ :=
    (ae_general_pathwise_limit hI φ U f hφ hU hUb hPE hcomp hf Ω₀ P₀ X₀ hX₀).exists
  let V : Plane → ℝ := fun x =>
    (lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X₀ n ω₀)) x).toReal
  refine ⟨V, hmem, hleast, hcont, ?_, ?_⟩
  · intro x hx
    have hn := hmem.2.1 x
    by_contra h
    have hz : V x = 0 := le_antisymm (le_of_not_gt h) hn
    exact LevelSet.false_of_isLocalMin hf.2.1 hmem.2.2.2.2.1 hx zero_lt_one
      (fun y _ => by change V x ≤ V y; rw [hz]; exact hmem.2.1 y)
  · intro Ω _ P _ X hX
    filter_upwards [ae_general_pathwise_limit hI φ U f hφ hU hUb hPE hcomp hf Ω P X hX]
      with ω hω
    obtain ⟨hmem', hleast', _, hconv⟩ := hω
    apply hconv.congr_right
    intro x hx
    exact le_antisymm (hleast' V hmem x) (hleast _ hmem' x)

end ParetoPeeling
