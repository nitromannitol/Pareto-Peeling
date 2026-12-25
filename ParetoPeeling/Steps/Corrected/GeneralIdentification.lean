import ParetoPeeling.Steps.Corrected.GeneralTheorem
import ParetoPeeling.Steps.Corrected.GeneralIdentificationMember
import ParetoPeeling.Proofs.Sec4.Comparison

/-! # Identification with a quasiconcave Dirichlet solution -/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- A Dirichlet solution with convex positive superlevels is the general
peeling limit. This is the quasiconcave identification, Theorem Q. -/
theorem thm11QuasiconcaveIdentified (hI : LongestChainBoxInput) :
    Thm11QuasiconcaveIdentifiedStmt.{u} := by
  intro φ U f w hφ hU hUb hPE hcomp hf hw hconv
  obtain ⟨V, hmem, hleast, hcont, hpos, hlimit⟩ :=
    thm11General hI φ U f hφ hU hUb hPE hcomp hf
  have hind := generalSupersolution_indicator_of_convex_superlevels hU hUb hf hw hconv
  have hVw : ∀ x ∈ U, V x ≤ w x := by
    intro x hx
    simpa [indicator_of_mem hx] using hleast (U.indicator w) hind x
  have hwV : ∀ x ∈ U, w x ≤ V x := by
    apply lemma44_comparison φ U f hU hUb hf.2.1 hf.2.2 w V
      hw.1.upperSemicontinuousOn (hcont.lowerSemicontinuous.lowerSemicontinuousOn _)
      hw.2.1.2.1 hmem.2.2.2.2.1
    intro x hx
    have hxU : x ∉ U := by
      rw [hU.frontier_eq] at hx
      exact hx.2
    rw [hw.2.2 x hx, hmem.2.2.2.1 x hxU]
  have heq : EqOn V w (closure U) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact le_antisymm (hVw x hxU) (hwV x hxU)
    · have hxf : x ∈ frontier U := by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩
      rw [hmem.2.2.2.1 x hxU, hw.2.2 x hxf]
  refine ⟨V, hmem, hleast, hcont, hpos, heq, ?_, ?_⟩
  · intro v hv
    exact eqOn_closure_of_isViscositySolutionDirichlet lemma44_comparison hU hUb hf hv hw
  · intro Ω _ P _ X hX
    filter_upwards [hlimit Ω P X hX] with ω hω
    exact hω.congr_right heq

/-- The locally semiconcave identification, Theorem I, follows
from the stronger quasiconcave identification. -/
theorem thm11Identified (hI : LongestChainBoxInput) : Thm11IdentifiedStmt.{u} := by
  intro φ U f w hφ hU hUb hPE hcomp hf hw _ hconv
  exact thm11QuasiconcaveIdentified hI φ U f w hφ hU hUb hPE hcomp hf hw hconv

end ParetoPeeling
