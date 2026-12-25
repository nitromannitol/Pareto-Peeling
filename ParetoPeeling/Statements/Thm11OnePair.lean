import ParetoPeeling.Statements.Section1

/-! # Theorem 1.1 for one opposite pair of facets

The conclusion of `Thm11ParetoConvergenceStmt`, restricted to norms whose corner set
consists of one opposite pair. The quantification over Poisson processes permits arbitrary
couplings across indices.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- Theorem 1.1 with the additional hypothesis that the corner set is one opposite pair.
The original `HasBoundaryFacet` hypothesis is redundant given the corner-set hypothesis;
it is retained to display the restriction of the original statement explicitly. -/
def Thm11OnePairStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet →
    (∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
      (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U u → EqOn u ū (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

end ParetoPeeling
