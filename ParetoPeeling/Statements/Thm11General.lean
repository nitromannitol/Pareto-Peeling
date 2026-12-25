import ParetoPeeling.Statements.Section1

/-! # Theorem 1.1: the finite-witness least supersolution

The finite-witness condition is global and includes points and witnesses
outside the domain.
-/

open MeasureTheory Filter Set

namespace ParetoPeeling

universe u

/-- The finite-witness property: at an interior point of a finite Pareto hull,
the function is at least the value at one of the witnesses. For a nonempty
finite set this is the same as being at least the minimum witness value. -/
def HasFiniteWitnessProperty (φ : PlanarNorm) (b : Plane → ℝ) : Prop :=
  ∀ F : Finset Plane, F.Nonempty → ∀ x ∈ interior (paretoHull φ (F : Set Plane)),
    ∃ z ∈ F, b z ≤ b x

/-- The bounded nonnegative lower semicontinuous viscosity supersolutions with
zero extension and the finite-witness property. -/
def IsGeneralPeelingSupersolution (φ : PlanarNorm) (U : Set Plane)
    (f b : Plane → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x, b x ≤ C) ∧ (∀ x, 0 ≤ b x) ∧
    LowerSemicontinuous b ∧ (∀ x ∉ U, b x = 0) ∧
    IsViscositySupersolution φ.effHamiltonian f U b ∧
    HasFiniteWitnessProperty φ b

/-- The least member of the finite-witness supersolution class is deterministic
and is the almost sure uniform limit of the rescaled heights for every coupling
of the prescribed Poisson clouds. The least member is continuous and positive in the domain. -/
def Thm11GeneralStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    ∃ V : Plane → ℝ, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b : Plane → ℝ, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) V atTop (closure U)

/-- Local semiconcavity in the sense of quadratic perturbations of concave
functions, as in Theorem I. -/
def IsLocallySemiconcaveOn (U : Set Plane) (w : Plane → ℝ) : Prop :=
  ∀ x ∈ U, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ Metric.ball x r ⊆ U ∧
    ConcaveOn ℝ (Metric.ball x r) (fun y => w y - C / 2 * ‖y‖ ^ 2)

/-- Identification under the positive-superlevel and local semiconcavity
assumptions of Theorem I. The
candidate is a Dirichlet solution on the closure; its values outside the
closure are immaterial. -/
def Thm11IdentifiedStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f w : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    IsViscositySolutionDirichlet φ.effHamiltonian f U w → IsLocallySemiconcaveOn U w →
    (∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) →
    ∃ V : Plane → ℝ, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b : Plane → ℝ, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧ EqOn V w (closure U) ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U v → EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

/-- Theorem Q: the positive
superlevel condition suffices without local semiconcavity. -/
def Thm11QuasiconcaveIdentifiedStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f w : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatible φ U → IsAdmissibleDensity U f →
    IsViscositySolutionDirichlet φ.effHamiltonian f U w →
    (∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) →
    ∃ V : Plane → ℝ, IsGeneralPeelingSupersolution φ U f V ∧
      (∀ b : Plane → ℝ, IsGeneralPeelingSupersolution φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧ EqOn V w (closure U) ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U v → EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

/-- Theorem R: convexity of the inverse square-root density gives convex
positive superlevels of the Dirichlet solution and identifies the peeling
limit. No boundary extension or positive global lower bound on the density
is imposed. -/
def Thm11InverseRootConvexStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet →
    U.Nonempty → IsOpen U → Bornology.IsBounded U → Convex ℝ U →
    IsCompatible φ U → IsAdmissibleDensity U f →
    ConvexOn ℝ U (fun x => (Real.sqrt (f x))⁻¹) →
    ∃ w : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧
      (∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U v →
        EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n)
          (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

/-- Theorem J: a density depending continuously and positively on the
homogeneous support envelope admits the indicated change of dependent variable.
No limiting value of `F` at zero is required. -/
def Thm11LevelDensityStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (V : Plane → ℝ) (T : ℝ) (F : ℝ → ℝ),
    φ.HasBoundaryFacet → U.Nonempty → IsOpen U → Bornology.IsBounded U →
    Convex ℝ U → IsCompatible φ U →
    (∀ x, V x = sInf ((fun p : Plane =>
      (sSup ((fun y : Plane => inner ℝ p y) '' closure U) - inner ℝ p x) /
        Real.sqrt (φ.effHamiltonian p)) '' {p | 0 < φ.effHamiltonian p})) →
    T = sSup (V '' closure U) → ContinuousOn F (Set.Ioc 0 T) →
    (∀ s ∈ Set.Ioc 0 T, 0 < F s) →
    (∃ M : ℝ, ∀ s ∈ Set.Ioc 0 T, F s ≤ M) →
    let f : Plane → ℝ := fun x => F (V x)
    let w : Plane → ℝ := fun x => intervalIntegral (fun s => Real.sqrt (F s)) 0 (V x) volume
    IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U v →
        EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n)
          (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

/-- Theorem B: separable positive densities are transported by their
coordinate primitives to a constant density on a convex domain. -/
def Thm11ProductDensityStmt : Prop :=
  ∀ (φ : PlanarNorm) (α β : ℝ → ℝ) (D : Set Plane) (c : ℝ),
    (∀ x : Plane, φ x = |x 0| + |x 1|) → Continuous α → Continuous β →
    (∀ t, 0 < α t) → (∀ t, 0 < β t) →
    Function.Surjective (fun t => intervalIntegral α 0 t volume) →
    Function.Surjective (fun t => intervalIntegral β 0 t volume) →
    D.Nonempty → IsOpen D → Bornology.IsBounded D → Convex ℝ D → 0 < c →
    let T : Plane → Plane := fun x => pt (intervalIntegral α 0 (x 0) volume)
      (intervalIntegral β 0 (x 1) volume)
    let U := T ⁻¹' D
    let f : Plane → ℝ := fun x => c * α (x 0) * β (x 1)
    let w : Plane → ℝ := fun x => Real.sqrt c * sInf ((fun p : Plane =>
      (sSup ((fun y : Plane => inner ℝ p y) '' closure D) - inner ℝ p (T x)) /
        Real.sqrt (φ.effHamiltonian p)) '' {p | 0 < φ.effHamiltonian p})
    IsOpen U ∧ Bornology.IsBounded U ∧ IsParetoEfficient φ U ∧ IsCompatible φ U ∧
      (∃ m M : ℝ, 0 < m ∧ ∀ x ∈ closure U, m ≤ f x ∧ f x ≤ M) ∧
      IsViscositySolutionDirichlet φ.effHamiltonian f U w ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U v →
        EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n)
          (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

end ParetoPeeling
