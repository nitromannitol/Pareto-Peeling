import ParetoPeelingAudit.LimitShapes.PlanarVocabulary

/-! Dirichlet solutions, level-set evolutions, and the statements of the three corollaries. -/

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

universe u

namespace ParetoPeeling

def IsViscositySolution (H f : Plane → ℝ) (U : Set Plane) (u : Plane → ℝ) : Prop :=
  ContinuousOn u U ∧ IsViscositySubsolution H f U u ∧ IsViscositySupersolution H f U u

def IsViscositySolutionDirichlet (H f : Plane → ℝ) (U : Set Plane) (u : Plane → ℝ) : Prop :=
  ContinuousOn u (closure U) ∧ IsViscositySolution H f U u ∧ ∀ x ∈ frontier U, u x = 0

def levelSetFunction (u : Plane → ℝ) (z : Plane × ℝ) : ℝ :=
  u z.1 - z.2

def spaceTimeDomain (U : Set Plane) : Set (Plane × ℝ) :=
  U ×ˢ Ioi (0 : ℝ)

open scoped ContDiff in
def IsSpaceTimeTestFunctionAt (ψ : Plane × ℝ → ℝ) (z₀ : Plane × ℝ) : Prop :=
  ∃ V ∈ 𝓝 z₀, ContDiffOn ℝ ∞ ψ V

noncomputable def spatialGradient (ψ : Plane × ℝ → ℝ) (z : Plane × ℝ) : Plane :=
  gradient (fun x => ψ (x, z.2)) z.1

noncomputable def timeDerivative (ψ : Plane × ℝ → ℝ) (z : Plane × ℝ) : ℝ :=
  deriv (fun t => ψ (z.1, t)) z.2

def SpaceTimeTouchesFromAbove (ψ w : Plane × ℝ → ℝ) (z₀ : Plane × ℝ) : Prop :=
  ∃ r > 0, (∀ z ∈ Metric.closedBall z₀ r, w z ≤ ψ z) ∧ ψ z₀ = w z₀

def SpaceTimeTouchesFromBelow (ψ w : Plane × ℝ → ℝ) (z₀ : Plane × ℝ) : Prop :=
  ∃ r > 0, (∀ z ∈ Metric.closedBall z₀ r, ψ z ≤ w z) ∧ ψ z₀ = w z₀

noncomputable def levelSetOperator (H f : Plane → ℝ) (x : Plane) (a : ℝ) (p : Plane) : ℝ :=
  Real.sqrt (f x) * a + Real.sqrt (H p)

def IsLevelSetViscositySubsolution (H f : Plane → ℝ) (U : Set Plane) (w : Plane × ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn w (spaceTimeDomain U) ∧
    ∀ z₀ ∈ spaceTimeDomain U, ∀ ψ : Plane × ℝ → ℝ, IsSpaceTimeTestFunctionAt ψ z₀ →
      SpaceTimeTouchesFromAbove ψ w z₀ →
        levelSetOperator H f z₀.1 (timeDerivative ψ z₀) (spatialGradient ψ z₀) ≤ 0

def IsLevelSetViscositySupersolution (H f : Plane → ℝ) (U : Set Plane) (v : Plane × ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn v (spaceTimeDomain U) ∧
    ∀ z₀ ∈ spaceTimeDomain U, ∀ ψ : Plane × ℝ → ℝ, IsSpaceTimeTestFunctionAt ψ z₀ →
      SpaceTimeTouchesFromBelow ψ v z₀ →
        0 ≤ levelSetOperator H f z₀.1 (timeDerivative ψ z₀) (spatialGradient ψ z₀)

def IsLevelSetViscositySolution (H f : Plane → ℝ) (U : Set Plane) (v : Plane × ℝ → ℝ) : Prop :=
  ContinuousOn v (spaceTimeDomain U) ∧ IsLevelSetViscositySubsolution H f U v ∧
    IsLevelSetViscositySupersolution H f U v

def geometricFlow (U : Set Plane) (u : Plane → ℝ) (t : ℝ) : Set Plane :=
  {x ∈ U | 0 < levelSetFunction u (x, t)}

def TendstoHausdorff (K : ℕ → Set Plane) (K₀ : Set Plane) : Prop :=
  Tendsto (fun n => Metric.hausdorffEDist (K n) K₀) atTop (𝓝 0)

def Cor11ConvexPeelingStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), ¬ φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K → K ⊆ U → ∀ M : ℝ,
        ∀ᶠ n in atTop, ∀ x ∈ K, M ≤ rescaledHeight φ n (X n ω) x

def Cor12CompatibleCounterexampleStmt : Prop :=
  ∃ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet ∧ IsOpen U ∧
    Bornology.IsBounded U ∧ IsParetoEfficient φ U ∧ ¬ IsCompatible φ U ∧ IsAdmissibleDensity U f ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ¬ ∃ ū : Plane → ℝ, ContinuousOn ū (closure U) ∧
        TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

def Thm11ConclusionWith (φ : PlanarNorm) (U : Set Plane) (f ū : Plane → ℝ) : Prop :=
  IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
    (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.effHamiltonian f U u → EqOn u ū (closure U)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

def Thm11ConclusionFor (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ ū : Plane → ℝ, Thm11ConclusionWith.{u} φ U f ū

def Cor13CorrectedWith (φ : PlanarNorm) (U : Set Plane) (f ū : Plane → ℝ) : Prop :=
  IsViscositySolutionDirichlet φ.effHamiltonian f U ū ∧
    IsLevelSetViscositySolution φ.effHamiltonian f U (levelSetFunction ū) ∧
    geometricFlow U ū 0 = U ∧
    (∀ t : ℝ, 0 ≤ t → interior {x ∈ U | levelSetFunction ū (x, t) = 0} = ∅) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
        closure (geometricFlow U ū t) = {x ∈ closure U | t ≤ ū x} →
        TendstoHausdorff (fun n => closure (peel φ (X n ω) ⌊Real.sqrt n * t⌋₊))
          (closure (geometricFlow U ū t))

def Cor13CorrectedFor (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ ū : Plane → ℝ, Cor13CorrectedWith.{u} φ U f ū

end ParetoPeeling
