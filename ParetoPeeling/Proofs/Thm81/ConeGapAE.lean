import ParetoPeeling.Proofs.Thm81.ConeGapMain
import ParetoPeeling.Proofs.Thm81.ConeGapTaylor
import ParetoPeeling.Proofs.Thm81.ConeGapFinite
import ParetoPeeling.Proofs.Thm81.ConeGapMovingUniform
import ParetoPeeling.Steps.Thm81.BoundaryRealLimits
import ParetoPeeling.Steps.Thm81.LimitPairViscosity

/-! # Theorem 8.1: the almost-sure cone-gap upper test (`Thm81ConeGapAE`)

The reduction of `Thm81ConeGapAE` (the cone-gap lemma) to the named input
`Thm81MovingIntervalUpperAE` (ConeGapMovingUniform.lean):

* the deterministic core `coneGap_of_sample` (ConeGapMain.lean) for each sample;
* the Taylor estimate `coneGap_taylor` (ConeGapTaylor.lean);
* the almost-sure finiteness and containment of the clouds `coneGap_ae_finite_inside`
  (ConeGapFinite.lean);
* the almost-sure real upper limit `poisson_exists_ae_real_peeling_limits_with_boundary`
  (Steps/Thm81/BoundaryRealLimits.lean);
* the universal moving-interval bound `Thm81MovingIntervalUpperAE`, a named hypothesis. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling.HigherDim

universe v

/-- The Taylor bound of the cone-gap test holds in every dimension (from `coneGap_taylor`). -/
theorem coneGapTaylorBound_holds (d : ℕ) : ConeGapTaylorBound d := by
  intro ψ x hψ K hKc hKs hneg ε hε0 hε1
  exact coneGap_taylor hKc hKs hψ hneg hε0 hε1

/-- The almost-sure cone-gap upper test, from the universal moving-interval upper bound. -/
theorem thm81ConeGapAE_of_moving (hUMB : Thm81MovingIntervalUpperAE.{v}) :
    Thm81ConeGapAE.{v} := by
  intro d hd g hg U hU hbd hEff Ω mΩ P hP X hX
  obtain ⟨_, _, hreal⟩ := poisson_exists_ae_real_peeling_limits_with_boundary hd hU hbd hEff X hX
  have hfin := coneGap_ae_finite_inside hU hbd X hX
  have hM := hUMB d hd g hg U hU hbd Ω P X hX
  filter_upwards [hreal, hfin, hM] with ω hω hfω hMω
  dsimp only at hω
  obtain ⟨_, hau, _⟩ := hω
  refine coneGap_of_sample hd hg hbd (coneGapTaylorBound_holds d) (fun n => X n ω) hfω ?_ hMω
  intro z
  exact ⟨_, (hau z).symm⟩

end ParetoPeeling.HigherDim
