import ParetoPeeling.Steps.Thm81.ComparisonSteps
import ParetoPeeling.Steps.Thm81.UpperHalfRelaxed
import ParetoPeeling.Proofs.Thm81.CompCore

/-! # Theorem 8.1 convergence step: reduction to the almost-sure comparison pair

`Thm81CompLimitPair` is a deterministic existence statement. It does not mention the Poisson
clouds `X n`, so it cannot identify the half-relaxed limits of their heights, and it cannot give
the convergence of one realization. The random form that the convergence step needs is
`Thm81CompLimitPairAE`: for each probability space carrying Poisson clouds `X n` of intensities
`poissonIntensity U n`, almost surely the upper and lower half-relaxed limits of the rescaled
heights `n ^ (-1/d) * heightReal (X n ω)` are real functions `a` and `c` with the properties of
`Thm81CompLimitPair`.

The reduction uses the comparison with every efficient-level supersolution. For a
least member `V` of the finite-witness class, `a ≤ V` by `thm81CompCore`, `V ≤ c` by leastness
of `V`, and `c ≤ a` by the pair. So `a = V = c` on the whole space, and equal half-relaxed limits
on the compact `closure U` give uniform convergence. -/

open MeasureTheory Filter Set

namespace ParetoPeeling.HigherDim

universe u

/-- The almost-sure comparison pair for the heights of the given Poisson clouds. On a
probability-one event the half-relaxed limits are the real functions `a` (upper) and `c`
(lower), and they have the properties of `Thm81CompLimitPair`. -/
def Thm81CompLimitPairAE : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : (Fin d × Bool) → Space d → ℝ, HasNormalizedConeShapes g →
    ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U → IsParetoEfficient linfNorm U →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set (Space d)),
      (∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) →
      ∀ᵐ ω ∂P, ∃ a c : Space d → ℝ,
        (∀ x, (a x : EReal) = upperHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x) ∧
        (∀ x, (c x : EReal) = lowerHalfRelaxedLimit (fun n => rescaledHeight linfNorm n (X n ω)) x) ∧
        UpperSemicontinuous a ∧ (∃ C, ∀ x, a x ≤ C) ∧ (∀ x, 0 ≤ a x) ∧
        (∀ x ∉ U, a x = 0) ∧ (∀ x, c x ≤ a x) ∧
        IsPeelingSupersolution (chainHamiltonian g) U c ∧ ConeGapUpperTest g U a

/-- Uniform convergence to every least member of the finite-witness class, from the almost-sure
comparison pair, the proved comparison core `thm81CompCore`, and the two named inputs
`Thm81HamiltonianStep` and `Thm81ConeBoundaryVanishing`. -/
theorem thm81Convergence_of_limitPairAE (hh : Thm81HamiltonianStep)
    (hL : Thm81ConeBoundaryVanishing) (hpair : Thm81CompLimitPairAE.{u}) :
    Thm81ConvergenceStep.{u} := by
  intro d hd g hg U hU hbd hEff V hV hleast Ω _ P _ X hX
  filter_upwards [hpair d hd g hg U hU hbd hEff Ω P X hX] with ω hω
  obtain ⟨a, c, hae, hce, hausc, hbdd, hnn, hzero, hca, hcS, hgap⟩ := hω
  have hav : ∀ x, a x ≤ V x :=
    thm81CompCore d hd g hg (hL d hd g hg) (hh d hd g hg) U hU hbd hEff a hausc hbdd hnn hzero
      hgap V hV
  have hvc : ∀ x, V x ≤ c x := hleast c hcS
  have hac : ∀ x, a x = V x := fun x => le_antisymm (hav x) ((hvc x).trans (hca x))
  have hcv : ∀ x, c x = V x := fun x => le_antisymm ((hca x).trans (hav x)) (hvc x)
  refine tendstoUniformlyOn_of_halfRelaxedLimit_eq hbd.isCompact_closure (g := V) ?_ ?_
  · intro x _
    rw [← hae x, hac x]
  · intro x _
    rw [← hce x, hcv x]

end ParetoPeeling.HigherDim
