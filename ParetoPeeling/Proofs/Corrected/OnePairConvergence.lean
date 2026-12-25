import ParetoPeeling.Statements.Thm11OnePair
import ParetoPeeling.Proofs.Corrected.OnePairSubsolution
import ParetoPeeling.Proofs.Sec4.Prop43Conditional
import ParetoPeeling.Steps.Sec1.Thm11

/-! # Convergence for one opposite pair of facets -/

open MeasureTheory Filter Set Topology

namespace ParetoPeeling

universe u

/-- The pathwise convergence statement for one pair of facets. -/
theorem onePair_ae_exists_solution (hI : LongestChainBoxInput)
    {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ} (hφ : φ.HasBoundaryFacet)
    {p : Plane} (hp : p ∈ φ.cornerSet) (hpair : φ.cornerSet = {p, -p})
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hPE : IsParetoEfficient φ U)
    (hcomp : IsCompatible φ U) (hf : IsAdmissibleDensity U f)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) :
    ∀ᵐ ω ∂P, ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
      TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U) := by
  have h42 : Lemma42LInfEstimateStmt.{u} :=
    lemma42_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)
  have h43 : Lemma43BoundaryContinuityCorrectedStmt.{u} :=
    lemma43Corrected_of_prop41_prop31 (prop41 thm21) (prop31_of_input hI)
  have h44 : Prop44SupersolutionStmt.{u} :=
    prop44_of_prop61_lemmas (prop61 hI) (lemma71 (lemma62 thm21) thm21) (lemma72Exists lemma76) lemma73
  obtain ⟨C, -, hC⟩ := h42 φ U f hφ hU hUb hf
  obtain ⟨A, -, hA⟩ := h43 φ U hUb hU hPE hcomp
  filter_upwards [hC Ω P X hX, hA f hf Ω P X hX, onePair_subsolution hI φ U f p hp hpair
    hU hUb hf Ω P X hX, h44 φ U f hφ hU hUb hf Ω P X hX] with ω h1 h2 h3 h4
  exact exists_isViscositySolutionDirichlet_tendstoUniformlyOn lemma44_comparison hU hUb hf
    (fun n _ y => rescaledHeight_nonneg φ n (X n ω) y) h1 h2.2 h3 h4

/-- Theorem 1.1 under the hypothesis of one opposite pair of maximal facets. -/
theorem thm11OnePair (hI : LongestChainBoxInput) : Thm11OnePairStmt.{u} := by
  intro φ U f hφ hpair hU hUb hPE hcomp hf
  obtain ⟨p, hp, hpair⟩ := hpair
  obtain ⟨Ω₀, _, P₀, _, X₀, hX₀⟩ := thm11PoissonRealizationStep.{u} U f hU hUb hf
  haveI : (ae P₀).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P₀)
  obtain ⟨-, ū, hū, -⟩ :=
    (onePair_ae_exists_solution hI hφ hp hpair hU hUb hPE hcomp hf Ω₀ P₀ X₀ hX₀).exists
  refine ⟨ū, hū, fun u' hu' => eqOn_closure_of_isViscositySolutionDirichlet
    lemma44_comparison hU hUb hf hu' hū, ?_⟩
  intro Ω _ P _ X hX
  filter_upwards [onePair_ae_exists_solution hI hφ hp hpair hU hUb hPE hcomp hf Ω P X hX] with ω hω
  obtain ⟨ū', hū', hconv⟩ := hω
  exact hconv.congr_right (eqOn_closure_of_isViscositySolutionDirichlet
    lemma44_comparison hU hUb hf hū' hū)

end ParetoPeeling
