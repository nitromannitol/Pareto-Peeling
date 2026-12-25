import ParetoPeeling.Assembly.Main
import ParetoPeeling.Steps.Sec3.HammersleyMeanTwo

/-! # Planar results without literature-input hypotheses

Calder's planar complete-convergence theorem, proved as `longestChainBoxInput_holds`, supplies the
hypothesis `LongestChainBoxInput` in the planar longest-chain and corrected peeling results of
`ParetoPeeling.Assembly.Main`. Each theorem below is the corresponding `_final` theorem applied to the
proved input. The corrected Theorem 1.1 family (Theorems Q, I, A, H, R, J, B, K, L, the corrected
Corollary 1.3 and the corner-indexed statements) is in `ParetoPeeling.Assembly.UnconditionalCorrected`.
-/

namespace ParetoPeeling

universe u

/-! ## Section 1 -/

/-- The printed Dirichlet formulation of Theorem 1.1 fails. -/
theorem thm11_false_unconditional : ¬ Thm11ParetoConvergenceStmt.{u} :=
  thm11_false longestChainBoxInput_holds

/-- The printed Dirichlet formulation of Theorem 1.1 under the backward-cone drop hypothesis. -/
theorem thm11Conditional_unconditional : Thm11ConditionalStmt.{u} :=
  thm11Conditional_final longestChainBoxInput_holds

/-- Corollary 1.1, the convex peeling limit. -/
theorem cor11_unconditional : Cor11ConvexPeelingStmt.{u} :=
  cor11_final longestChainBoxInput_holds

/-- Corollary 1.2, absence of a uniform limit for a compatible norm. -/
theorem cor12_unconditional : Cor12CompatibleCounterexampleStmt.{u} :=
  cor12_final longestChainBoxInput_holds

/-- Corollary 1.3 as printed fails. -/
theorem cor13_false_unconditional : ¬ Cor13LevelSetStmt.{u} :=
  cor13_false longestChainBoxInput_holds

/-! ## Section 3 -/

/-- The planar longest-chain convergence theorem. -/
theorem prop31_unconditional : Prop31LongestChainStmt.{u} :=
  prop31_final longestChainBoxInput_holds

/-- The nondominated-sorting consistency theorem. -/
theorem prop32_unconditional : Prop32NDSConsistencyStmt.{u} :=
  prop32_final longestChainBoxInput_holds

/-! ## Section 4 -/

/-- Lemma 4.2, the uniform estimate of the rescaled heights. -/
theorem lemma42_unconditional : Lemma42LInfEstimateStmt.{u} :=
  lemma42_final longestChainBoxInput_holds

/-- Lemma 4.3 in its corrected form, continuity at the boundary. -/
theorem lemma43Corrected_unconditional : Lemma43BoundaryContinuityCorrectedStmt.{u} :=
  lemma43Corrected_final longestChainBoxInput_holds

/-- Proposition 4.3 as printed fails. -/
theorem prop43_false_unconditional : ¬ Prop43SubsolutionStmt.{u} :=
  prop43_false longestChainBoxInput_holds

/-- Proposition 4.3 under the backward-cone drop hypothesis. -/
theorem prop43Conditional_unconditional : Prop43ConditionalStmt.{u} :=
  prop43Conditional_final longestChainBoxInput_holds

/-- Proposition 4.4, the supersolution property of the lower limit. -/
theorem prop44_unconditional : Prop44SupersolutionStmt.{u} :=
  prop44_final longestChainBoxInput_holds

/-! ## Section 6 -/

/-- Proposition 6.1, the conditional supersolution property. -/
theorem prop61_unconditional : Prop61ConditionalSupersolutionStmt.{u} :=
  prop61_final longestChainBoxInput_holds

/-! ## Theorem 1.1 -/

/-- The corrected finite-witness least-supersolution theorem. -/
theorem thm11General_unconditional : Thm11GeneralStmt.{u} :=
  thm11General_final longestChainBoxInput_holds

end ParetoPeeling
