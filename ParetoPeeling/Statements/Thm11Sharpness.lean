import ParetoPeeling.Statements.Thm11OnePair

/-! # Sharpness of the one-facet-pair theorem

Theorems K and L: the class of norms for which the Dirichlet conclusion holds for all admissible data,
and the failure of that conclusion for constant density when the norm has two pairs of facets.
All Poisson sequences below may have arbitrary couplings.
-/

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace ParetoPeeling

universe u

/-- Two distinct opposite pairs of maximal facets, represented by dual corners. -/
def HasTwoFacetPairs (φ : PlanarNorm) : Prop :=
  ∃ p ∈ φ.cornerSet, ∃ q ∈ φ.cornerSet, q ≠ p ∧ q ≠ -p

/-- The conclusion of Theorem 1.1 for a fixed norm and data. -/
def SharpnessConvergenceConclusion (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
    (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U u →
      EqOn u ū (closure U)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      Filter.Eventually (fun sample => TendstoUniformlyOn
        (fun n => rescaledHeight φ n (X n sample)) ū atTop (closure U)) (MeasureTheory.ae P)

/-- Theorem K: the equivalence and its smooth-density, parallelogram counterexample.
The strict upper test witnesses failure of the subsolution inequality and lies where
the density is locally constant. -/
def Thm11SharpnessKStmt : Prop :=
  ∀ φ : PlanarNorm, φ.HasBoundaryFacet →
    ((∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) ↔
      ∀ U f, IsOpen U → Bornology.IsBounded U → IsParetoEfficient φ U →
        IsCompatible φ U → IsAdmissibleDensity U f → SharpnessConvergenceConclusion.{u} φ U f) ∧
    (HasTwoFacetPairs φ → ∃ (U : Set Plane) (f : Plane → ℝ),
      (∃ (L : Plane ≃ₗ[ℝ] Plane) (D : ℝ), 0 < D ∧
        U = L '' {x | |x 0| < D ∧ |x 1| < D}) ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧ IsParetoEfficient φ U ∧
      IsCompatible φ U ∧ ContDiff ℝ ∞ f ∧
      (∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ f x ∧ f x ≤ b) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        Filter.Eventually (fun sample => ∃ x ∈ U, ∃ ψ : Plane → ℝ,
          (∃ V ∈ 𝓝 x, ∀ y ∈ V, f y = f x) ∧
          IsSmoothTestFunctionAt ψ x ∧
          TouchesFromAboveEReal ψ
            (upperHalfRelaxedLimit (fun n => rescaledHeight φ n (X n sample))) x ∧
          f x < φ.effHamiltonian (gradient ψ x)) (MeasureTheory.ae P))

/-- The explicit local profile in the area-preserving coordinates of Theorem L. -/
noncomputable def sharpnessLocalProfile (R : ℝ) (z : Plane) : ℝ :=
  2 * min (Real.sqrt ((1 - z 0) * (R - z 1)))
    (Real.sqrt ((R + z 0) * (1 + z 1)))

/-- Theorem L: constant-density counterexamples, including the explicit local limit.
The limit is asserted uniformly on every compact subset of the displayed open ball;
no global convergence is claimed. -/
def Thm11SharpnessLStmt : Prop :=
  ∀ φ : PlanarNorm, HasTwoFacetPairs φ →
    ∃ (U : Set Plane) (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ),
      2 < R ∧ LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ IsConnected U ∧ ¬ Convex ℝ U ∧
      IsParetoEfficient φ U ∧ IsCompatible φ U ∧
      M '' Metric.ball (0 : Plane) (1 / 4 : ℝ) ⊆ U ∧
      ¬ IsViscositySubsolution φ.effHamiltonian (fun _ => 1)
        (M '' Metric.ball (0 : Plane) (1 / 4 : ℝ))
        (fun x => sharpnessLocalProfile R (M.symm x)) ∧
      (∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ 0 ∧
        TouchesFromAbove ψ (fun x => sharpnessLocalProfile R (M.symm x)) 0 ∧
        1 < φ.effHamiltonian (gradient ψ 0)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ))) →
        Filter.Eventually (fun sample => ∀ K : Set Plane, IsCompact K →
          K ⊆ M '' Metric.ball (0 : Plane) (1 / 4 : ℝ) →
          TendstoUniformlyOn (fun n => rescaledHeight φ n (X n sample))
            (fun x => sharpnessLocalProfile R (M.symm x)) atTop K) (MeasureTheory.ae P)

end ParetoPeeling
