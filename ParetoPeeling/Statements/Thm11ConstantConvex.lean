import ParetoPeeling.Statements.Section1

/-! # Constant-density convex-domain replacement for Theorem 1.1

The printed Dirichlet formulation of Theorem 1.1 is refuted (`thm11_false`). This file states the
constant-density, convex-domain replacement. Its formula is
stated separately, independently of convergence.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace ParetoPeeling

universe u

/-- The support function of a set in the Euclidean plane. For the formula below
the set is a nonempty compact closure, so the supremum is finite and attained. -/
noncomputable def constantConvexSupport (K : Set Plane) (p : Plane) : ℝ :=
  sSup ((fun y : Plane => ⟪p, y⟫_ℝ) '' K)

/-- The support-function envelope in the constant-density replacement theorem.
The infimum is taken only over covectors with strictly positive Hamiltonian. -/
noncomputable def constantConvexEnvelope (φ : PlanarNorm) (U : Set Plane) (c : ℝ)
    (x : Plane) : ℝ :=
  Real.sqrt c * sInf ((fun p : Plane =>
    (constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ) /
      Real.sqrt (φ.effHamiltonian p)) '' {p | 0 < φ.effHamiltonian p})

/-- Existence, uniqueness on the closure, and almost sure uniform convergence
for constant density on a nonempty convex domain. The random clouds have
arbitrary coupling across indices, as in `Thm11ParetoConvergenceStmt`. The
density is required to equal the positive constant only on `U`.
Pareto efficiency follows from convexity via Lemma 4.1 and is retained for consistency.
Admissibility follows from positive constant density on `U` and is likewise retained. -/
def Thm11ConstantConvexStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    U.Nonempty → Convex ℝ U → (∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) →
    ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
      (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U u → EqOn u ū (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

/-- The unique Dirichlet solution in the constant-convex theorem is the
support-function envelope on the closure of the domain. -/
def Thm11ConstantConvexFormulaStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (c : ℝ),
    φ.HasBoundaryFacet → IsOpen U → Bornology.IsBounded U → IsParetoEfficient φ U →
    IsCompatible φ U → IsAdmissibleDensity U f → U.Nonempty → Convex ℝ U →
    0 < c → (∀ x ∈ U, f x = c) →
    ∀ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū →
      EqOn ū (constantConvexEnvelope φ U c) (closure U)

end ParetoPeeling
