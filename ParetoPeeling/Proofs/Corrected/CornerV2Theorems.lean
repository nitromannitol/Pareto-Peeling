import ParetoPeeling.Proofs.Corrected.CornerV2Equivalence
import ParetoPeeling.Steps.Corrected.GeneralTheorem
import ParetoPeeling.Proofs.Corrected.InverseRootExistence
import ParetoPeeling.Proofs.Corrected.CorollaryJ
import ParetoPeeling.Proofs.Corrected.BLocalTheorem
import ParetoPeeling.Proofs.Corrected.ConstantConvex
import ParetoPeeling.Steps.Corrected.ConstantConvexDirichlet
import ParetoPeeling.Proofs.Corrected.OnePairConvergence
import ParetoPeeling.Proofs.Corrected.SharpnessP1TheoremK
import ParetoPeeling.Proofs.Corrected.SharpnessP1TheoremL

/-! # Corrected Theorem 1.1 family with corner-indexed geometry -/

namespace ParetoPeeling

universe u

theorem thm11GeneralV2 (hI : LongestChainBoxInput) : Thm11GeneralStmtV2.{u} :=
  thm11GeneralStmtV2_iff.mpr (thm11General hI)

theorem thm11InverseRootConvexV2 (hI : LongestChainBoxInput) :
    Thm11InverseRootConvexStmtV2.{u} :=
  thm11InverseRootConvexStmtV2_iff.mpr (thm11InverseRootConvex hI)

theorem thm11LevelDensityV2 (hI : LongestChainBoxInput) : Thm11LevelDensityStmtV2.{u} :=
  thm11LevelDensityStmtV2_iff.mpr (thm11LevelDensity hI)

theorem thm11ProductDensityLocalV2 (hI : LongestChainBoxInput) :
    Thm11ProductDensityLocalStmtV2.{u} :=
  thm11ProductDensityLocalStmtV2_iff.mpr (thm11ProductDensityLocal hI)

theorem thm11ConstantConvexV2 (hI : LongestChainBoxInput) :
    Thm11ConstantConvexStmtV2.{u} :=
  thm11ConstantConvexStmtV2_iff.mpr (thm11ConstantConvex hI)

theorem thm11ConstantConvexFormulaV2 : Thm11ConstantConvexFormulaStmtV2 :=
  thm11ConstantConvexFormulaStmtV2_iff.mpr thm11ConstantConvexFormula

theorem thm11OnePairV2 (hI : LongestChainBoxInput) : Thm11OnePairStmtV2.{u} :=
  thm11OnePairStmtV2_iff.mpr (thm11OnePair hI)

theorem thm11SharpnessKV2 (hI : LongestChainBoxInput) : Thm11SharpnessKStmtV2.{u} :=
  thm11SharpnessKStmtV2_iff.mpr (thm11SharpnessK hI)

theorem thm11SharpnessLV2 (hI : LongestChainBoxInput) : Thm11SharpnessLStmtV2.{u} :=
  thm11SharpnessLStmtV2_iff.mpr (thm11SharpnessL hI)

end ParetoPeeling
