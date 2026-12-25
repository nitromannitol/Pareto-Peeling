import ParetoPeeling.Proofs.Thm81.LowerViscosityFinal
import ParetoPeeling.Proofs.Thm81.LowerViscosityZeroProof
import ParetoPeeling.Proofs.Thm81.LowerViscosityTwoConeHolds
import ParetoPeeling.Proofs.Thm81.LowerViscosityOneConeAE
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL4
import ParetoPeeling.Proofs.Thm81.MovingIntervalAuxProofL5
import ParetoPeeling.Steps.Thm81.BoundaryRealLimits
import ParetoPeeling.Steps.Thm81.LimitPairViscosity
import ParetoPeeling.Steps.Thm81.MovingIntervalAssembly
import ParetoPeeling.External.Talagrand

/-! # Input (A): the lower viscosity inequality for the comparison pair

`Thm81LowerViscosityAE` (the lower viscosity lemma, the almost-sure viscosity inequality
for the lower half-relaxed limit) is assembled from its cases:
* the zero-gradient case `thm81LowerZeroGradientAE_holds` and the two-active-cone case
  `thm81LowerTwoConeAE_holds` (proved);
* the one-active-cone case `thm81LowerOneConeAE_of_moving`, from the moving-interval bounds
  `thm81MovingIntervalBounds_holds`, which carries the Talagrand input `TalagrandProductConcentrationInput`
  as its only hypothesis.
The pointwise combination is `isViscositySupersolution_of_pointwise`, and the almost-sure facts are those
of `poisson_exists_ae_real_peeling_limits_with_boundary`. -/

open MeasureTheory ProbabilityTheory Filter Set

namespace ParetoPeeling.HigherDim

universe v

/-- The lower viscosity input (A) from its two named cases (the one-cone and two-cone inputs). -/
theorem thm81LowerViscosityAE_of_inputs (hT : Thm81LowerTwoConeAE.{v})
    (hO : Thm81LowerOneConeAE.{v}) : Thm81LowerViscosityAE.{v} := by
  intro d hd g hg U hU hbd hEff Ω _ P _ X hX
  obtain ⟨C, -, hbase⟩ := poisson_exists_ae_real_peeling_limits_with_boundary hd hU hbd hEff X hX
  have hZ := thm81LowerZeroGradientAE_holds.{v} d hd U hU hbd hEff Ω P X hX
  have hT' := hT d hd U hU hbd hEff Ω P X hX
  have hO' := hO d hd g hg U hU hbd hEff Ω P X hX
  filter_upwards [hbase, hZ, hT', hO'] with ω hω hZω hTω hOω
  obtain ⟨hceq, -, hlsc, -, -, -, -, hpos, hfw, -⟩ := hω
  refine isViscositySupersolution_of_pointwise hd hlsc hfw ?_ hZω hTω hOω
  intro x hx
  rw [← hceq x]
  exact EReal.coe_pos.mpr (hpos x hx)

/-- **Input (A) holds**, from the Talagrand input: the two-cone case is proved, and the one-cone case
comes from the moving-interval bounds (`thm81MovingIntervalBounds_holds`, with the proved L4 and L5
inputs). The only hypothesis is `TalagrandProductConcentrationInput`. -/
theorem thm81LowerViscosityAE_holds (hTal : TalagrandProductConcentrationInput) :
    Thm81LowerViscosityAE.{v} :=
  thm81LowerViscosityAE_of_inputs thm81LowerTwoConeAE_holds
    (thm81LowerOneConeAE_of_moving (thm81MovingIntervalBounds_holds hTal
      thm81ConeIntervalUpperSemicont_holds thm81RationalDenseLinf_holds thm81ShapeContinuousLinf_holds))

end ParetoPeeling.HigherDim
