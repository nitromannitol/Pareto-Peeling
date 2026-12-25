import ParetoPeeling.Statements.Thm11CornerV2

/-! # Equivalence of corner-indexed and legacy statements -/

namespace ParetoPeeling

universe u

theorem cornerHamiltonian_eq (φ : PlanarNorm) :
    φ.cornerEffHamiltonian = φ.effHamiltonian :=
  funext φ.cornerEffHamiltonian_eq

theorem constantConvexEnvelopeV2_eq (φ : PlanarNorm) (U : Set Plane) (c : ℝ) :
    constantConvexEnvelopeV2 φ U c = constantConvexEnvelope φ U c := by
  funext x
  simp only [constantConvexEnvelopeV2, constantConvexEnvelope, cornerHamiltonian_eq]

theorem thm11GeneralStmtV2_iff : Thm11GeneralStmtV2.{u} ↔ Thm11GeneralStmt.{u} := by
  simp only [Thm11GeneralStmtV2, Thm11GeneralStmt, IsGeneralPeelingSupersolutionV2, IsGeneralPeelingSupersolution, isCompatibleV2_iff, cornerHamiltonian_eq]

theorem thm11InverseRootConvexStmtV2_iff : Thm11InverseRootConvexStmtV2.{u} ↔ Thm11InverseRootConvexStmt.{u} := by
  simp only [Thm11InverseRootConvexStmtV2, Thm11InverseRootConvexStmt, isCompatibleV2_iff, cornerHamiltonian_eq]

theorem thm11LevelDensityStmtV2_iff : Thm11LevelDensityStmtV2.{u} ↔ Thm11LevelDensityStmt.{u} := by
  simp only [Thm11LevelDensityStmtV2, Thm11LevelDensityStmt, isCompatibleV2_iff, cornerHamiltonian_eq]

theorem thm11ProductDensityLocalStmtV2_iff : Thm11ProductDensityLocalStmtV2.{u} ↔ Thm11ProductDensityLocalStmt.{u} := by
  simp only [Thm11ProductDensityLocalStmtV2, Thm11ProductDensityLocalStmt, isCompatibleV2_iff, cornerHamiltonian_eq]

theorem thm11ConstantConvexStmtV2_iff : Thm11ConstantConvexStmtV2.{u} ↔ Thm11ConstantConvexStmt.{u} := by
  simp only [Thm11ConstantConvexStmtV2, Thm11ConstantConvexStmt, isCompatibleV2_iff, cornerHamiltonian_eq]

theorem thm11ConstantConvexFormulaStmtV2_iff : Thm11ConstantConvexFormulaStmtV2 ↔ Thm11ConstantConvexFormulaStmt := by
  simp only [Thm11ConstantConvexFormulaStmtV2, Thm11ConstantConvexFormulaStmt, constantConvexEnvelopeV2_eq, isCompatibleV2_iff, cornerHamiltonian_eq]

theorem thm11OnePairStmtV2_iff : Thm11OnePairStmtV2.{u} ↔ Thm11OnePairStmt.{u} := by
  simp only [Thm11OnePairStmtV2, Thm11OnePairStmt, isCompatibleV2_iff, cornerHamiltonian_eq]

theorem thm11SharpnessKStmtV2_iff : Thm11SharpnessKStmtV2.{u} ↔ Thm11SharpnessKStmt.{u} := by
  simp only [Thm11SharpnessKStmtV2, Thm11SharpnessKStmt, SharpnessConvergenceConclusionV2, SharpnessConvergenceConclusion, isCompatibleV2_iff, cornerHamiltonian_eq]

theorem thm11SharpnessLStmtV2_iff : Thm11SharpnessLStmtV2.{u} ↔ Thm11SharpnessLStmt.{u} := by
  simp only [Thm11SharpnessLStmtV2, Thm11SharpnessLStmt, isCompatibleV2_iff, cornerHamiltonian_eq]

end ParetoPeeling
