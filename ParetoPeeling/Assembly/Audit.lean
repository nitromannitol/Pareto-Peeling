import ParetoPeeling.Assembly.Main
import ParetoPeeling.Assembly.UnconditionalCorrected
import ParetoPeeling.Proofs.Thm81.ReplacementFinal

/-!
# Audit of the final assembly

For every numbered result of the paper, in the order of the paper: an
`example` that checks the type of its `_final` theorem (`ParetoPeeling.Assembly.Main`) against its statement in
`ParetoPeeling.Statements`, and `#print axioms` of the `_final` theorem (expected: at most `propext`, `Classical.choice`,
`Quot.sound`). Conditional declarations retain literature inputs (`ParetoPeeling.External`) as explicit hypotheses.
Both inputs are proved, and every declaration below that takes an input has a hypothesis-free form whose name ends in `_unconditional`
(`ParetoPeeling.Assembly.Unconditional`, `ParetoPeeling.Assembly.UnconditionalCorrected`,
`HigherDim.thm81Replacement_unconditional`); each is checked next to the declaration it comes from.

Notation: "∃" marks the attained form `Lemma72DualTwoExistsStmt` of Lemma 7.2 that Proposition 7.1 uses. The planar input `LongestChainBoxInput` (Calder 2016, Theorem 3) is proved by
`longestChainBoxInput_holds`. Talagrand 1995, Theorem 4.1.1, is proved by `HigherDim.talagrandProductConcentrationInput_holds`.

| result | statement | status |
|---|---|---|
| Theorem 1.1 | `Thm11GeneralStmt` | proved from LongestChainBoxInput: the least finite-witness supersolution (`thm11General_final`, `thm11General_unconditional`) |
| Theorem 1.1, printed Dirichlet form | `Thm11ParetoConvergenceStmt` | refuted from LongestChainBoxInput (`thm11_false`, `thm11_false_unconditional`); its coincidence cases are proved |
| Printed Dirichlet formulation, conditional | `Thm11ConditionalStmt` | proved from LongestChainBoxInput and the backward-cone drop hypothesis (`thm11Conditional_unconditional`) |
| Theorem 1.1 (last sentence) | `Thm11HamiltonianStmt` | proved |
| Corollary 1.1 | `Cor11ConvexPeelingStmt` | proved from input LongestChainBoxInput (route avoiding the gap of the printed proof; `cor11_unconditional`) |
| Corollary 1.2 | `Cor12CompatibleCounterexampleStmt` | proved from input LongestChainBoxInput (route avoiding P4.3, `cor12`; `cor12_unconditional`) |
| Corollary 1.3 | `Cor13LevelSetStmt` | REFUTED as stated (from LongestChainBoxInput; cor13_false, cor13_false_unconditional) |
| Corollary 1.3 corrected candidate (support) | `Cor13LevelSetCorrectedCandidateStmt` | derived from the printed Dirichlet formulation by `cor13Corrected`; that formulation is refuted from LongestChainBoxInput (`thm11_false`) |
| Proposition 2.1 | `Prop21DPPStmt` | proved |
| Theorem 2.1 | `Thm21DurierStmt` | proved (compact A, no citation) |
| Corollary 2.1 | `Cor21Stmt` | proved |
| Corollary 2.2 | `Cor22ThisseStmt` | proved |
| Proposition 2.2 | `Prop22Stmt` | proved |
| Proposition 2.3 | `Prop23KeyDualityStmt` | proved |
| Proposition 2.4 | `Prop24NoncoerciveStmt` | proved |
| Lemma 2.2 | `Lemma22LocalBoundednessStmt` | proved (as printed; support form proved too) |
| Lemma 2.2 (support) | `Lemma22LocalBoundednessCorrectedStmt` | proved |
| Proposition 2.5 | `Prop25Stmt` | proved |
| Proposition 2.6 | `Prop26ContinuityStmt` | proved |
| Lemma 2.3 (SUPPORT, corrected) | `Lemma23AffineInvarianceStmt` | proved corrected; printed refuted (lemma23Printed_false) |
| Lemma 2.3 printed | `Lemma23AffineInvariancePrintedStmt` | FALSE (refuted) |
| Corollary 2.3 (SUPPORT, corrected) | `Cor23AffineStmt` | proved corrected; printed refuted (cor23Printed_false) |
| Corollary 2.3 printed | `Cor23AffinePrintedStmt` | FALSE (refuted) |
| Proposition 3.1 | `Prop31LongestChainStmt` | proved from input LongestChainBoxInput (`prop31_unconditional`) |
| Proposition 3.2 | `Prop32NDSConsistencyStmt` | proved from input LongestChainBoxInput (`prop32_unconditional`) |
| Lemma 3.1 (SUPPORT, corrected) | `Lemma31NDSChangeOfVariablesCorrectedStmt` | proved corrected; printed proved too (lemma31_final) |
| Lemma 3.1 printed | `Lemma31NDSChangeOfVariablesStmt` | proved (finite A: both laws are the Dirac mass at 0) |
| Proposition 4.1 | `Prop41CompareToNDSStmt` | proved |
| Proposition 4.2 | `Prop42BasicBoundaryStmt` | proved |
| Lemma 4.1 | `Lemma41ConvexEfficientStmt` | proved |
| Lemma 4.2 | `Lemma42LInfEstimateStmt` | proved from input LongestChainBoxInput (`lemma42_unconditional`) |
| Lemma 4.3 (SUPPORT, corrected) | `Lemma43BoundaryContinuityCorrectedStmt` | proved corrected from input LongestChainBoxInput (`lemma43Corrected_unconditional`); printed refuted (lemma43Printed_false) |
| Lemma 4.3 printed | `Lemma43BoundaryContinuityStmt` | FALSE (refuted) |
| Proposition 4.3 | `Prop43SubsolutionStmt` | REFUTED as stated (from LongestChainBoxInput; prop43_false, prop43_false_unconditional) |
| Proposition 4.3 conditional (support) | `Prop43ConditionalStmt` | proved from LongestChainBoxInput and the backward-cone drop hypothesis (`prop43Conditional_unconditional`) |
| Backward-cone drops (support) | `hasBackwardConeDrops_of_quasiconcaveOn` | proved from quasi-concavity |
| Proposition 4.4 | `Prop44SupersolutionStmt` | proved from input LongestChainBoxInput (through P6.1; `prop44_unconditional`) |
| Lemma 4.4 | `Lemma44ComparisonStmt` | proved |
| Proposition 4.5 | `Prop45PolyhedralCompatibleStmt` | proved |
| Proposition 4.6 | `Prop46CounterexampleStmt` | proved |
| Proposition 6.1 | `Prop61ConditionalSupersolutionStmt` | proved from input LongestChainBoxInput (`prop61_unconditional`) |
| Lemma 6.1 | `Lemma61LegendreConvexStmt` | proved |
| Lemma 6.2 | `Lemma62ConeReductionStmt` | proved |
| Lemma 6.3 printed | `Lemma63ForcePeelStmt` | FALSE (refuted, lemma63Printed_false) |
| Lemma 6.3 (SUPPORT, corrected) | `Lemma63ForcePeelCorrectedStmt` | proved corrected |
| Proposition 7.1 | `Prop71DegenerateDirectionsStmt` | proved |
| Lemma 7.1 | `Lemma71DualOneStmt` | proved (second route from the printed L7.5 too: lemma71_of_lemma75) |
| Lemma 7.2 | `Lemma72DualTwoStmt` | proved (from L7.6; attained form L7.2∃ proved too) |
| Lemma 7.2∃ (support) | `Lemma72DualTwoExistsStmt` | proved |
| Lemma 7.3 | `Lemma73NonzeroStmt` | proved |
| Lemma 7.4 | `Lemma74BoxGrowthStmt` | proved |
| Proposition 7.2 | `Prop72LLNStmt` | proved |
| Lemma 7.5 | `Lemma75UnidirectionalGrowthStmt` | proved |
| Lemma 7.6 | `Lemma76ReducedPlanarGrowthStmt` | proved |
| Proposition 7.3 | `Prop73SpecialParetoStmt` | proved |
| Lemma 7.7 | `Lemma77SpecialPlanarGrowthStmt` | proved |
| Proposition 7.4 | `Prop74BasicGeneralityStmt` | proved |
| Proposition 7.5 | `Prop75EpsilonChoiceStmt` | proved |
| Proposition 7.6 | `Prop76ConvexityStmt` | proved |
| Lemma 7.8 | `Lemma78LimitingDirectionStmt` | proved |
| Lemma 7.9 | `Lemma79ConvexThingStmt` | proved |
| Theorem 8.1 | `Thm81LInfConvergenceStmt` | REFUTED as printed (outright, d = 3, thm81_false); the replacement `Thm81ReplacementStmt` is proved (`thm81Replacement_unconditional`) |
| Conjecture 8.1 | — | conjecture (no proof expected) |
| Theorem 8.2 | `Thm82ConvexHullStmt` | proved (from Theorem 2.1, no citation) |

Summary of the 50 numbered results, counting printed statements: 35 proved outright (including the
printed, degenerate Lemma 3.1); 7 proved from `LongestChainBoxInput` (Corollaries 1.1, 1.2,
Propositions 3.1, 3.2, 4.4, 6.1, Lemma 4.2); 3 printed formulations refuted from that input (the printed Dirichlet form of Theorem 1.1,
Corollary 1.3, Proposition 4.3); 5 refuted outright (Lemma 2.3, Corollary 2.3, Lemma 4.3, Lemma 6.3, and Theorem 8.1 as printed);
no numbered result is pending. The replacement of Theorem 8.1 (`Thm81ReplacementStmt`) is proved (`thm81Replacement_unconditional`). The corrected Theorem 1.1 is the finite-witness least-supersolution statement `Thm11GeneralStmt`. Conjecture 8.1 is not a numbered result.

## Theorem 1.1 and coincidence cases

| replacement | statement | status |
|---|---|---|
| Theorem 1.1 (finite-witness least supersolution) | `Thm11GeneralStmt` | proved from LongestChainBoxInput (`thm11General_final`, `thm11General_unconditional`); the statement includes "V continuous, V > 0 in U" |
| Theorem A (constant density, convex domain) | `Thm11ConstantConvexStmt` | proved from LongestChainBoxInput (`thm11ConstantConvex_final`, `thm11ConstantConvex_unconditional`) |
| Theorem A formula | `Thm11ConstantConvexFormulaStmt` | proved (`thm11ConstantConvexFormula_final`) |
| Theorem A hypotheses (ℓ¹, open square) | `thm11ConstantConvex_hypotheses_final` | proved: A is not vacuous |
| Theorem H (one opposite facet pair) | `Thm11OnePairStmt` | proved from LongestChainBoxInput (`thm11OnePair_final`, `thm11OnePair_unconditional`) |
| Theorem H hypotheses (P4.6 norm, diamond) | `thm11OnePair_hypotheses_final` | proved: H is not vacuous |
| Theorem Q (quasiconcave identification of V) | `Thm11QuasiconcaveIdentifiedStmt` | proved from LongestChainBoxInput (`thm11QuasiconcaveIdentified_final`, `thm11QuasiconcaveIdentified_unconditional`) |
| Theorem I (semiconcave identification of V) | `Thm11IdentifiedStmt` | proved from LongestChainBoxInput (from Q, `thm11Identified_final`, `thm11Identified_unconditional`) |
| Corollary 1.3 corrected, transfer | `Thm11ConclusionFor φ U f → Cor13CorrectedFor φ U f` | proved (`cor13Corrected_of_conclusion_final`) |
| Corollary 1.3 corrected on Q, I, A, H | `Cor13CorrectedWith` (Q, I), `Cor13CorrectedFor` (A, H) | proved from LongestChainBoxInput (`cor13CorrectedWith_quasiconcave_final`, `cor13CorrectedWith_identified_final`, `cor13CorrectedFor_constantConvex_final`, `cor13CorrectedFor_onePair_final`; hypothesis-free: the same names with `_unconditional` in place of `_final`) |
| Theorem R (convex inverse square-root density, corollary of `Thm11GeneralStmt`) | `Thm11InverseRootConvexStmt` | proved from LongestChainBoxInput (Perron + quasiconcave majorant, `thm11InverseRootConvex_final`, `thm11InverseRootConvex_unconditional`) |
| Theorem J (level densities of the support envelope, corollary of `Thm11GeneralStmt`) | `Thm11LevelDensityStmt` | proved from LongestChainBoxInput (via Q, `thm11LevelDensity_final`, `thm11LevelDensity_unconditional`) |
| Theorem B (product densities) | `Thm11ProductDensityStmt` | proved from LongestChainBoxInput (`thm11ProductDensity`, `thm11ProductDensity_unconditional`) |
| Theorems K, L (sharpness of H) | `Thm11SharpnessKStmt`, `Thm11SharpnessLStmt` | proved from LongestChainBoxInput (`thm11SharpnessK`, `thm11SharpnessL`, `thm11SharpnessK_unconditional`, `thm11SharpnessL_unconditional`) |
-/

namespace ParetoPeeling

universe u u'

-- Theorem 1.1, printed Dirichlet form: REFUTED as stated (from LongestChainBoxInput)
example : LongestChainBoxInput → ¬ Thm11ParetoConvergenceStmt.{u} := thm11_false
#print axioms thm11_false
example : ¬ Thm11ParetoConvergenceStmt.{u} := thm11_false_unconditional
#print axioms thm11_false_unconditional

-- Printed Dirichlet formulation, conditional on the backward-cone drop hypothesis
example : LongestChainBoxInput → Thm11ConditionalStmt.{u} := thm11Conditional_final
#print axioms thm11Conditional_final
example : Thm11ConditionalStmt.{u} := thm11Conditional_unconditional
#print axioms thm11Conditional_unconditional

-- Theorem 1.1 (last sentence): proved
example : Thm11HamiltonianStmt := thm11Hamiltonian_final
#print axioms thm11Hamiltonian_final

-- Corollary 1.1: proved from input LongestChainBoxInput (route avoiding the gap of the printed proof)
example : LongestChainBoxInput → Cor11ConvexPeelingStmt.{u} := cor11_final
#print axioms cor11_final
example : Cor11ConvexPeelingStmt.{u} := cor11_unconditional
#print axioms cor11_unconditional

-- Corollary 1.2: proved from input LongestChainBoxInput (route avoiding P4.3)
example : LongestChainBoxInput → Cor12CompatibleCounterexampleStmt.{u} := cor12_final
#print axioms cor12_final
example : Cor12CompatibleCounterexampleStmt.{u} := cor12_unconditional
#print axioms cor12_unconditional

-- Corollary 1.3: REFUTED as stated (from LongestChainBoxInput)
example : LongestChainBoxInput → ¬ Cor13LevelSetStmt.{u} := cor13_false
#print axioms cor13_false
example : ¬ Cor13LevelSetStmt.{u} := cor13_false_unconditional
#print axioms cor13_false_unconditional

-- Proposition 2.1: proved
example : Prop21DPPStmt := prop21_final
#print axioms prop21_final

-- Theorem 2.1: proved (compact A, no citation)
example : Thm21DurierStmt := thm21_final
#print axioms thm21_final

-- Corollary 2.1: proved
example : Cor21Stmt := cor21_final
#print axioms cor21_final

-- Corollary 2.2: proved
example : Cor22ThisseStmt := cor22_final
#print axioms cor22_final

-- Proposition 2.2: proved
example : Prop22Stmt := prop22_final
#print axioms prop22_final

-- Proposition 2.3: proved
example : Prop23KeyDualityStmt := prop23_final
#print axioms prop23_final

-- Proposition 2.4: proved
example : Prop24NoncoerciveStmt := prop24_final
#print axioms prop24_final

-- Lemma 2.2: proved (as printed; support form proved too)
example : Lemma22LocalBoundednessStmt := lemma22_final
#print axioms lemma22_final

-- Lemma 2.2 (support): proved
example : Lemma22LocalBoundednessCorrectedStmt := lemma22Corrected_final
#print axioms lemma22Corrected_final

-- Proposition 2.5: proved
example : Prop25Stmt := prop25_final
#print axioms prop25_final

-- Proposition 2.6: proved
example : Prop26ContinuityStmt := prop26_final
#print axioms prop26_final

-- Lemma 2.3 (SUPPORT, corrected): proved corrected; printed refuted (lemma23Printed_false)
example : Lemma23AffineInvarianceStmt := lemma23_final
#print axioms lemma23_final

-- Lemma 2.3 printed: FALSE (refuted)
example : ¬ Lemma23AffineInvariancePrintedStmt := lemma23Printed_false
#print axioms lemma23Printed_false

-- Corollary 2.3 (SUPPORT, corrected): proved corrected; printed refuted (cor23Printed_false)
example : Cor23AffineStmt := cor23_final
#print axioms cor23_final

-- Corollary 2.3 printed: FALSE (refuted)
example : ¬ Cor23AffinePrintedStmt := cor23Printed_false
#print axioms cor23Printed_false

-- Proposition 3.1: proved from input LongestChainBoxInput
example : LongestChainBoxInput → Prop31LongestChainStmt.{u} := prop31_final
#print axioms prop31_final
example : Prop31LongestChainStmt.{u} := prop31_unconditional
#print axioms prop31_unconditional

-- Proposition 3.2: proved from input LongestChainBoxInput
example : LongestChainBoxInput → Prop32NDSConsistencyStmt.{u} := prop32_final
#print axioms prop32_final
example : Prop32NDSConsistencyStmt.{u} := prop32_unconditional
#print axioms prop32_unconditional

-- Lemma 3.1 (SUPPORT, corrected): proved corrected; printed proved too (lemma31_final)
example : Lemma31NDSChangeOfVariablesCorrectedStmt.{u, u'} := lemma31Corrected_final
#print axioms lemma31Corrected_final

-- Lemma 3.1 printed: proved (finite A: both laws are the Dirac mass at 0)
example : Lemma31NDSChangeOfVariablesStmt.{u, u'} := lemma31_final
#print axioms lemma31_final

-- Proposition 4.1: proved
example : Prop41CompareToNDSStmt := prop41_final
#print axioms prop41_final

-- Proposition 4.2: proved
example : Prop42BasicBoundaryStmt := prop42_final
#print axioms prop42_final

-- Lemma 4.1: proved
example : Lemma41ConvexEfficientStmt := lemma41_final
#print axioms lemma41_final

-- Lemma 4.2: proved from input LongestChainBoxInput
example : LongestChainBoxInput → Lemma42LInfEstimateStmt.{u} := lemma42_final
#print axioms lemma42_final
example : Lemma42LInfEstimateStmt.{u} := lemma42_unconditional
#print axioms lemma42_unconditional

-- Lemma 4.3 (SUPPORT, corrected): proved corrected from input LongestChainBoxInput; printed refuted (lemma43Printed_false)
example : LongestChainBoxInput → Lemma43BoundaryContinuityCorrectedStmt.{u} := lemma43Corrected_final
#print axioms lemma43Corrected_final
example : Lemma43BoundaryContinuityCorrectedStmt.{u} := lemma43Corrected_unconditional
#print axioms lemma43Corrected_unconditional

-- Lemma 4.3 printed: FALSE (refuted)
example : ¬ Lemma43BoundaryContinuityStmt.{u} := lemma43Printed_false
#print axioms lemma43Printed_false

-- Proposition 4.3: REFUTED as stated (from LongestChainBoxInput)
example : LongestChainBoxInput → ¬ Prop43SubsolutionStmt.{u} := prop43_false
#print axioms prop43_false
example : ¬ Prop43SubsolutionStmt.{u} := prop43_false_unconditional
#print axioms prop43_false_unconditional

-- Conditional support and satisfiability of the drop hypothesis
example : LongestChainBoxInput → Prop43ConditionalStmt.{u} := prop43Conditional_final
#print axioms prop43Conditional_final
example : Prop43ConditionalStmt.{u} := prop43Conditional_unconditional
#print axioms prop43Conditional_unconditional
#check hasBackwardConeDrops_of_quasiconcaveOn
#print axioms hasBackwardConeDrops_of_quasiconcaveOn

-- Proposition 4.4: proved from input LongestChainBoxInput (through P6.1)
example : LongestChainBoxInput → Prop44SupersolutionStmt.{u} := prop44_final
#print axioms prop44_final
example : Prop44SupersolutionStmt.{u} := prop44_unconditional
#print axioms prop44_unconditional

-- Lemma 4.4: proved
example : Lemma44ComparisonStmt := lemma44_final
#print axioms lemma44_final

-- Proposition 4.5: proved
example : Prop45PolyhedralCompatibleStmt := prop45_final
#print axioms prop45_final

-- Proposition 4.6: proved
example : Prop46CounterexampleStmt := prop46_final
#print axioms prop46_final

-- Proposition 6.1: proved from input LongestChainBoxInput
example : LongestChainBoxInput → Prop61ConditionalSupersolutionStmt.{u} := prop61_final
#print axioms prop61_final
example : Prop61ConditionalSupersolutionStmt.{u} := prop61_unconditional
#print axioms prop61_unconditional

-- Lemma 6.1: proved
example : Lemma61LegendreConvexStmt := lemma61_final
#print axioms lemma61_final

-- Lemma 6.2: proved
example : Lemma62ConeReductionStmt := lemma62_final
#print axioms lemma62_final

-- Lemma 6.3 printed: refuted
example : ¬ Lemma63ForcePeelStmt := lemma63Printed_false
#print axioms lemma63Printed_false

-- Lemma 6.3 (SUPPORT, corrected): proved
example : Lemma63ForcePeelCorrectedStmt := lemma63Corrected_final
#print axioms lemma63Corrected_final

-- Proposition 7.1: proved
example : Prop71DegenerateDirectionsStmt.{u} := prop71_final
#print axioms prop71_final

-- Lemma 7.1: proved
example : Lemma71DualOneStmt.{u} := lemma71_final
#print axioms lemma71_final

-- Lemma 7.1, second route (note): from the printed Lemma 7.5 (lemma71_of_lemma75), independent of lemma71
example : Lemma71DualOneStmt.{u} := lemma71_of_lemma75 lemma75_final
#print axioms lemma71_of_lemma75

-- Lemma 7.2: proved (from L7.6; attained form L7.2∃ proved too)
example : Lemma72DualTwoStmt.{u} := lemma72_final
#print axioms lemma72_final

-- Lemma 7.2∃ (support): proved
example : Lemma72DualTwoExistsStmt.{u} := lemma72Exists_final
#print axioms lemma72Exists_final

-- Lemma 7.3: proved
example : Lemma73NonzeroStmt.{u} := lemma73_final
#print axioms lemma73_final

-- Lemma 7.4: proved
example : Lemma74BoxGrowthStmt.{u} := lemma74_final
#print axioms lemma74_final

-- Proposition 7.2: proved
example : Prop72LLNStmt.{u} := prop72_final
#print axioms prop72_final

-- Lemma 7.5: proved
example : Lemma75UnidirectionalGrowthStmt.{u} := lemma75_final
#print axioms lemma75_final

-- Lemma 7.6: proved
example : Lemma76ReducedPlanarGrowthStmt.{u} := lemma76_final
#print axioms lemma76_final

-- Proposition 7.3: proved
example : Prop73SpecialParetoStmt := prop73_final
#print axioms prop73_final

-- Lemma 7.7: proved
example : Lemma77SpecialPlanarGrowthStmt.{u} := lemma77_final
#print axioms lemma77_final

-- Proposition 7.4: proved
example : Prop74BasicGeneralityStmt := prop74_final
#print axioms prop74_final

-- Proposition 7.5: proved
example : Prop75EpsilonChoiceStmt := prop75_final
#print axioms prop75_final

-- Proposition 7.6: proved
example : Prop76ConvexityStmt := prop76_final
#print axioms prop76_final

-- Lemma 7.8: proved
example : Lemma78LimitingDirectionStmt := lemma78_final
#print axioms lemma78_final

-- Lemma 7.9: proved
example : Lemma79ConvexThingStmt := lemma79_final
#print axioms lemma79_final

-- Theorem 8.1 (as printed): refuted outright in dimension 3
example : ¬ Thm81LInfConvergenceStmt.{0} := thm81_false
#print axioms thm81_false

-- Theorem 8.1, replacement
example : TalagrandProductConcentrationInput → ParetoPeeling.HigherDim.Thm81ReplacementStmt.{0} :=
  ParetoPeeling.HigherDim.thm81Replacement_holds
#print axioms ParetoPeeling.HigherDim.thm81Replacement_holds
example : TalagrandProductConcentrationInput :=
  ParetoPeeling.HigherDim.talagrandProductConcentrationInput_holds
example : ParetoPeeling.HigherDim.Thm81ReplacementStmt.{0} :=
  ParetoPeeling.HigherDim.thm81Replacement_unconditional
#print axioms ParetoPeeling.HigherDim.talagrandProductConcentrationInput_holds
#print axioms ParetoPeeling.HigherDim.thm81Replacement_unconditional

-- Conjecture 8.1: conjecture (no proof expected)

-- Theorem 8.2: proved (from Theorem 2.1, no citation)
example : Thm82ConvexHullStmt := thm82_final
#print axioms thm82_final

-- Theorem 1.1 and coincidence cases

-- Theorem 1.1 (least finite-witness supersolution): proved from LongestChainBoxInput
example : LongestChainBoxInput → Thm11GeneralStmt.{u} := thm11General_final
#print axioms thm11General_final
example : Thm11GeneralStmt.{u} := thm11General_unconditional
#print axioms thm11General_unconditional

-- Theorems Q, I (identification of the limit of G): proved from LongestChainBoxInput
example : LongestChainBoxInput → Thm11QuasiconcaveIdentifiedStmt.{u} := thm11QuasiconcaveIdentified_final
#print axioms thm11QuasiconcaveIdentified_final
example : Thm11QuasiconcaveIdentifiedStmt.{u} := thm11QuasiconcaveIdentified_unconditional
#print axioms thm11QuasiconcaveIdentified_unconditional
example : LongestChainBoxInput → Thm11IdentifiedStmt.{u} := thm11Identified_final
#print axioms thm11Identified_final
example : Thm11IdentifiedStmt.{u} := thm11Identified_unconditional
#print axioms thm11Identified_unconditional

-- Corollary 1.3, corrected: transfer (proved) and the data classes Q, I, A, H (from LongestChainBoxInput)
#print axioms cor13Corrected_of_conclusion_final
#print axioms cor13CorrectedWith_quasiconcave_final
#print axioms cor13CorrectedWith_identified_final
#print axioms cor13CorrectedFor_constantConvex_final
#print axioms cor13CorrectedFor_onePair_final
example : ∀ {φ : PlanarNorm} {U : Set Plane} {f w : Plane → ℝ}, φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    IsViscositySolutionDirichlet φ.effHamiltonian f U w →
    (∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) → Cor13CorrectedWith.{u} φ U f w :=
  cor13CorrectedWith_quasiconcave_unconditional
#print axioms cor13CorrectedWith_quasiconcave_unconditional
example : ∀ {φ : PlanarNorm} {U : Set Plane} {f w : Plane → ℝ}, φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    IsViscositySolutionDirichlet φ.effHamiltonian f U w → IsLocallySemiconcaveOn U w →
    (∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) → Cor13CorrectedWith.{u} φ U f w :=
  cor13CorrectedWith_identified_unconditional
#print axioms cor13CorrectedWith_identified_unconditional
example : ∀ {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}, φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    U.Nonempty → Convex ℝ U → (∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) → Cor13CorrectedFor.{u} φ U f :=
  cor13CorrectedFor_constantConvex_unconditional
#print axioms cor13CorrectedFor_constantConvex_unconditional
example : ∀ {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}, φ.HasBoundaryFacet →
    (∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) → IsOpen U → Bornology.IsBounded U →
    IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f → Cor13CorrectedFor.{u} φ U f :=
  cor13CorrectedFor_onePair_unconditional
#print axioms cor13CorrectedFor_onePair_unconditional

-- Theorem A: proved from LongestChainBoxInput; formula proved; hypotheses satisfiable
example : LongestChainBoxInput → Thm11ConstantConvexStmt.{u} := thm11ConstantConvex_final
#print axioms thm11ConstantConvex_final
example : Thm11ConstantConvexStmt.{u} := thm11ConstantConvex_unconditional
#print axioms thm11ConstantConvex_unconditional
example : Thm11ConstantConvexFormulaStmt := thm11ConstantConvexFormula_final
#print axioms thm11ConstantConvexFormula_final
#print axioms thm11ConstantConvex_hypotheses_final

-- Theorem H: proved from LongestChainBoxInput; hypotheses satisfiable
example : LongestChainBoxInput → Thm11OnePairStmt.{u} := thm11OnePair_final
#print axioms thm11OnePair_final
example : Thm11OnePairStmt.{u} := thm11OnePair_unconditional
#print axioms thm11OnePair_unconditional
#print axioms thm11OnePair_hypotheses_final

-- Theorems R and J (density corollaries of G): proved from LongestChainBoxInput
example : LongestChainBoxInput → Thm11InverseRootConvexStmt.{u} := thm11InverseRootConvex_final
#print axioms thm11InverseRootConvex_final
example : Thm11InverseRootConvexStmt.{u} := thm11InverseRootConvex_unconditional
#print axioms thm11InverseRootConvex_unconditional
example : LongestChainBoxInput → Thm11LevelDensityStmt.{u} := thm11LevelDensity_final
#print axioms thm11LevelDensity_final
example : Thm11LevelDensityStmt.{u} := thm11LevelDensity_unconditional
#print axioms thm11LevelDensity_unconditional

-- Theorem B (product densities, global and local factors), Theorems K and L (sharpness of H)
example : Thm11ProductDensityStmt.{u} := thm11ProductDensity_unconditional
#print axioms thm11ProductDensity_unconditional
example : Thm11ProductDensityLocalStmt.{u} := thm11ProductDensityLocal_unconditional
#print axioms thm11ProductDensityLocal_unconditional
example : Thm11SharpnessKStmt.{u} := thm11SharpnessK_unconditional
#print axioms thm11SharpnessK_unconditional
example : Thm11SharpnessLStmt.{u} := thm11SharpnessL_unconditional
#print axioms thm11SharpnessL_unconditional

-- The least supersolution agrees with a Dirichlet solution (Theorem 1.1 against A, H, R)
example : ∀ {φ : PlanarNorm} {U : Set Plane} {f w : Plane → ℝ}, φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    Thm11ConclusionWith.{0} φ U f w →
    ∃ V, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧ Set.EqOn V w (closure U) :=
  least_supersolution_eqOn_of_dirichlet_convergence_unconditional
#print axioms least_supersolution_eqOn_of_dirichlet_convergence_unconditional
example : ∀ {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}, φ.HasBoundaryFacet →
    (∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) → IsOpen U → Bornology.IsBounded U →
    IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ Set.EqOn V w (closure U) :=
  least_supersolution_eqOn_one_pair_unconditional
#print axioms least_supersolution_eqOn_one_pair_unconditional
example : ∀ {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}, φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    U.Nonempty → Convex ℝ U → (∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) →
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ Set.EqOn V w (closure U) :=
  least_supersolution_eqOn_constant_convex_unconditional
#print axioms least_supersolution_eqOn_constant_convex_unconditional
example : ∀ {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ}, φ.HasBoundaryFacet → U.Nonempty →
    IsOpen U → Bornology.IsBounded U → Convex ℝ U → IsCompatible φ U → IsAdmissibleDensity U f →
    ConvexOn ℝ U (fun x => (Real.sqrt (f x))⁻¹) →
    ∃ V w, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧ Set.EqOn V w (closure U) :=
  least_supersolution_eqOn_inverse_root_convex_unconditional
#print axioms least_supersolution_eqOn_inverse_root_convex_unconditional

-- Corner-indexed statements of Theorems 1.1, R, J, B (local factors), A, H, K, L
example : Thm11GeneralStmtV2.{u} := thm11GeneralV2_unconditional
#print axioms thm11GeneralV2_unconditional
example : Thm11InverseRootConvexStmtV2.{u} := thm11InverseRootConvexV2_unconditional
#print axioms thm11InverseRootConvexV2_unconditional
example : Thm11LevelDensityStmtV2.{u} := thm11LevelDensityV2_unconditional
#print axioms thm11LevelDensityV2_unconditional
example : Thm11ProductDensityLocalStmtV2.{u} := thm11ProductDensityLocalV2_unconditional
#print axioms thm11ProductDensityLocalV2_unconditional
example : Thm11ConstantConvexStmtV2.{u} := thm11ConstantConvexV2_unconditional
#print axioms thm11ConstantConvexV2_unconditional
example : Thm11OnePairStmtV2.{u} := thm11OnePairV2_unconditional
#print axioms thm11OnePairV2_unconditional
example : Thm11SharpnessKStmtV2.{u} := thm11SharpnessKV2_unconditional
#print axioms thm11SharpnessKV2_unconditional
example : Thm11SharpnessLStmtV2.{u} := thm11SharpnessLV2_unconditional
#print axioms thm11SharpnessLV2_unconditional

end ParetoPeeling
