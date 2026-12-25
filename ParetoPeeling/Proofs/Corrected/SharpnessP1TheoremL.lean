import ParetoPeeling.Proofs.Corrected.SharpnessP1RectangleAssembly
import ParetoPeeling.Steps.Corrected.SharpnessP1UniformRectangleLimits

/-! # Constant-density sharpness theorem -/

namespace ParetoPeeling

universe u

/-- Theorem L: the constant-density construction has the prescribed local
scaling limit and fails the viscosity subsolution inequality. -/
theorem thm11SharpnessL (hI : LongestChainBoxInput) : Thm11SharpnessLStmt.{u} :=
  sharpnessP1_L_of_rectangle_limits hI (sharpnessP1_ae_uniform_rectangle_limits hI)

end ParetoPeeling
