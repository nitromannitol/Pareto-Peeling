import ParetoPeeling.Proofs.Thm81.ReplacementAssembly
import ParetoPeeling.Proofs.Thm81.LowerViscosityAssembly
import ParetoPeeling.Proofs.Thm81.ConeGapAEFinal
import ParetoPeeling.Steps.Thm81.TalagrandReindex

/-! # Theorem 8.1: the replacement

`Thm81ReplacementStmt` (Statements/Thm81Replacement.lean) is the replacement of the printed Theorem 8.1;
the printed reading is refuted in dimension 3 (`thm81_false`, ParetoPeeling.Assembly.Main). The replacement is
proved by `thm81Replacement_of_named_steps` from the two almost-sure inputs: (A) `thm81LowerViscosityAE_holds`
and (B) `thm81ConeGapAE_of_talagrand`. Talagrand's convex-distance inequality
(Talagrand 1995, Theorem 4.1.1) supplies the concentration input. -/

universe u

namespace ParetoPeeling.HigherDim

/-- **Theorem 8.1, replacement.** Under the Talagrand concentration input, the replacement
`Thm81ReplacementStmt` holds. -/
theorem thm81Replacement_holds (hTal : TalagrandProductConcentrationInput) :
    Thm81ReplacementStmt.{u} :=
  thm81Replacement_of_named_steps (thm81LowerViscosityAE_holds.{u} hTal)
    (thm81ConeGapAE_of_talagrand.{u} hTal)

/-- **Theorem 8.1, replacement.** The replacement holds using the
convex-distance concentration theorem. -/
theorem thm81Replacement_unconditional : Thm81ReplacementStmt.{u} :=
  thm81Replacement_holds talagrandProductConcentrationInput_holds

end ParetoPeeling.HigherDim
