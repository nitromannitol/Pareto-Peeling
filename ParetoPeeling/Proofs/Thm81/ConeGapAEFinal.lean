import ParetoPeeling.Proofs.Thm81.ConeGapAE
import ParetoPeeling.Proofs.Thm81.ConeGapUpperTarget

/-! # Theorem 8.1: the almost-sure cone-gap upper test from the Talagrand input (input (B))

Composition of `thm81ConeGapAE_of_moving` (ConeGapAE.lean) with the universal moving-interval
upper bound `thm81MovingIntervalUpperAE_of_talagrand` (ConeGapUpperTarget.lean). The only external
input is `TalagrandProductConcentrationInput`, the cited input of Theorem 8.1. -/

open MeasureTheory ProbabilityTheory Filter Set

universe v

namespace ParetoPeeling.HigherDim

/-- **Input (B) from the Talagrand input.** The almost-sure cone-gap upper test `Thm81ConeGapAE` holds,
carrying `TalagrandProductConcentrationInput` as a hypothesis. -/
theorem thm81ConeGapAE_of_talagrand (hTal : TalagrandProductConcentrationInput) :
    Thm81ConeGapAE.{v} :=
  thm81ConeGapAE_of_moving (thm81MovingIntervalUpperAE_of_talagrand hTal)

end ParetoPeeling.HigherDim
