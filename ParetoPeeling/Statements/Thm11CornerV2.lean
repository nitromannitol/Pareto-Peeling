import ParetoPeeling.Defs.NormV2
import ParetoPeeling.Statements.Thm11BLocal
import ParetoPeeling.Statements.Thm11ConstantConvex
import ParetoPeeling.Statements.Thm11Sharpness

/-! # Corner-indexed versions of the corrected Theorem 1.1 family -/

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

namespace ParetoPeeling

universe u

/-- Corner-indexed version. -/
def IsGeneralPeelingSupersolutionV2 (φ : PlanarNorm) (U : Set Plane)
    (f b : Plane → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x, b x ≤ C) ∧ (∀ x, 0 ≤ b x) ∧
    LowerSemicontinuous b ∧ (∀ x ∉ U, b x = 0) ∧
    IsViscositySupersolution φ.cornerEffHamiltonian f U b ∧
    HasFiniteWitnessProperty φ b

/-- Theorem 1.1 in corner-indexed form: convergence to the least
finite-witness supersolution. -/
def Thm11GeneralStmtV2 : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatibleV2 φ U → IsAdmissibleDensity U f →
    ∃ V : Plane → ℝ, IsGeneralPeelingSupersolutionV2 φ U f V ∧
      (∀ b : Plane → ℝ, IsGeneralPeelingSupersolutionV2 φ U f b → ∀ x, V x ≤ b x) ∧
      Continuous V ∧ (∀ x ∈ U, 0 < V x) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) V atTop (closure U)

/-- Corner-indexed version. -/
def Thm11InverseRootConvexStmtV2 : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet →
    U.Nonempty → IsOpen U → Bornology.IsBounded U → Convex ℝ U →
    IsCompatibleV2 φ U → IsAdmissibleDensity U f →
    ConvexOn ℝ U (fun x => (Real.sqrt (f x))⁻¹) →
    ∃ w : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U w ∧
      (∀ t : ℝ, 0 < t → Convex ℝ {x ∈ closure U | t ≤ w x}) ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U v →
        EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n)
          (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

/-- Corner-indexed version. -/
def Thm11LevelDensityStmtV2 : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (V : Plane → ℝ) (T : ℝ) (F : ℝ → ℝ),
    φ.HasBoundaryFacet → U.Nonempty → IsOpen U → Bornology.IsBounded U →
    Convex ℝ U → IsCompatibleV2 φ U →
    (∀ x, V x = sInf ((fun p : Plane =>
      (sSup ((fun y : Plane => inner ℝ p y) '' closure U) - inner ℝ p x) /
        Real.sqrt (φ.cornerEffHamiltonian p)) '' {p | 0 < φ.cornerEffHamiltonian p})) →
    T = sSup (V '' closure U) → ContinuousOn F (Set.Ioc 0 T) →
    (∀ s ∈ Set.Ioc 0 T, 0 < F s) →
    (∃ M : ℝ, ∀ s ∈ Set.Ioc 0 T, F s ≤ M) →
    let f : Plane → ℝ := fun x => F (V x)
    let w : Plane → ℝ := fun x => intervalIntegral (fun s => Real.sqrt (F s)) 0 (V x) volume
    IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U w ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U v →
        EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n)
          (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

/-- Corner-indexed version. -/
def Thm11ProductDensityLocalStmtV2 : Prop :=
  ∀ (φ : PlanarNorm) (α β : ℝ → ℝ) (a₁ a₂ b₁ b₂ s t : ℝ) (U : Set Plane) (c : ℝ),
    (∀ x : Plane, φ x = |x 0| + |x 1|) →
    s ∈ Ioo a₁ a₂ → t ∈ Ioo b₁ b₂ →
    ContinuousOn α (Ioo a₁ a₂) → ContinuousOn β (Ioo b₁ b₂) →
    (∀ r ∈ Ioo a₁ a₂, 0 < α r) → (∀ r ∈ Ioo b₁ b₂, 0 < β r) →
    (∃ M : ℝ, ∀ r ∈ Ioo a₁ a₂, α r ≤ M) → (∃ M : ℝ, ∀ r ∈ Ioo b₁ b₂, β r ≤ M) →
    U.Nonempty → IsOpen U → (∀ x ∈ U, x 0 ∈ Ioo a₁ a₂ ∧ x 1 ∈ Ioo b₁ b₂) → 0 < c →
    let T : Plane → Plane := fun x => pt (intervalIntegral α s (x 0) volume)
      (intervalIntegral β t (x 1) volume)
    Convex ℝ (T '' U) →
    let D := T '' U
    let f : Plane → ℝ := fun x => c * α (x 0) * β (x 1)
    let w : Plane → ℝ := fun x => Real.sqrt c * sInf ((fun p : Plane =>
      (sSup ((fun y : Plane => inner ℝ p y) '' closure D) - inner ℝ p (T x)) /
        Real.sqrt (φ.cornerEffHamiltonian p)) '' {p | 0 < φ.cornerEffHamiltonian p})
    Bornology.IsBounded U ∧ IsParetoEfficient φ U ∧ IsCompatibleV2 φ U ∧
      IsAdmissibleDensity U f ∧
      IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U w ∧
      (∀ v : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U v →
        EqOn v w (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n)
          (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) w atTop (closure U)

/-- Corner-indexed version. -/
noncomputable def constantConvexEnvelopeV2 (φ : PlanarNorm) (U : Set Plane) (c : ℝ)
    (x : Plane) : ℝ :=
  Real.sqrt c * sInf ((fun p : Plane =>
    (constantConvexSupport (closure U) p - ⟪p, x⟫_ℝ) /
      Real.sqrt (φ.cornerEffHamiltonian p)) '' {p | 0 < φ.cornerEffHamiltonian p})

/-- Corner-indexed version. -/
def Thm11ConstantConvexStmtV2 : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatibleV2 φ U → IsAdmissibleDensity U f →
    U.Nonempty → Convex ℝ U → (∃ c : ℝ, 0 < c ∧ ∀ x ∈ U, f x = c) →
    ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U ū ∧
      (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U u → EqOn u ū (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

/-- Corner-indexed version. -/
def Thm11ConstantConvexFormulaStmtV2 : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) (c : ℝ),
    φ.HasBoundaryFacet → IsOpen U → Bornology.IsBounded U → IsParetoEfficient φ U →
    IsCompatibleV2 φ U → IsAdmissibleDensity U f → U.Nonempty → Convex ℝ U →
    0 < c → (∀ x ∈ U, f x = c) →
    ∀ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U ū →
      EqOn ū (constantConvexEnvelopeV2 φ U c) (closure U)

/-- Corner-indexed version. -/
def Thm11OnePairStmtV2 : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet →
    (∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) → IsOpen U →
    Bornology.IsBounded U → IsParetoEfficient φ U → IsCompatibleV2 φ U → IsAdmissibleDensity U f →
    ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U ū ∧
      (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U u → EqOn u ū (closure U)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => rescaledHeight φ n (X n ω)) ū atTop (closure U)

/-- Corner-indexed version. -/
def SharpnessConvergenceConclusionV2 (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ ū : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U ū ∧
    (∀ u : Plane → ℝ, IsViscositySolutionDirichlet φ.cornerEffHamiltonian f U u →
      EqOn u ū (closure U)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      Filter.Eventually (fun sample => TendstoUniformlyOn
        (fun n => rescaledHeight φ n (X n sample)) ū atTop (closure U)) (MeasureTheory.ae P)

open scoped ContDiff

/-- Corner-indexed version. -/
def Thm11SharpnessKStmtV2 : Prop :=
  ∀ φ : PlanarNorm, φ.HasBoundaryFacet →
    ((∃ p ∈ φ.cornerSet, φ.cornerSet = {p, -p}) ↔
      ∀ U f, IsOpen U → Bornology.IsBounded U → IsParetoEfficient φ U →
        IsCompatibleV2 φ U → IsAdmissibleDensity U f → SharpnessConvergenceConclusionV2.{u} φ U f) ∧
    (HasTwoFacetPairs φ → ∃ (U : Set Plane) (f : Plane → ℝ),
      (∃ (L : Plane ≃ₗ[ℝ] Plane) (D : ℝ), 0 < D ∧
        U = L '' {x | |x 0| < D ∧ |x 1| < D}) ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧ IsParetoEfficient φ U ∧
      IsCompatibleV2 φ U ∧ ContDiff ℝ ∞ f ∧
      (∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ f x ∧ f x ≤ b) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        Filter.Eventually (fun sample => ∃ x ∈ U, ∃ ψ : Plane → ℝ,
          (∃ V ∈ 𝓝 x, ∀ y ∈ V, f y = f x) ∧
          IsSmoothTestFunctionAt ψ x ∧
          TouchesFromAboveEReal ψ
            (upperHalfRelaxedLimit (fun n => rescaledHeight φ n (X n sample))) x ∧
          f x < φ.cornerEffHamiltonian (gradient ψ x)) (MeasureTheory.ae P))

/-- Corner-indexed version. -/
def Thm11SharpnessLStmtV2 : Prop :=
  ∀ φ : PlanarNorm, HasTwoFacetPairs φ →
    ∃ (U : Set Plane) (M : Plane ≃ₗ[ℝ] Plane) (R : ℝ),
      2 < R ∧ LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1 ∧
      IsOpen U ∧ Bornology.IsBounded U ∧ IsConnected U ∧ ¬ Convex ℝ U ∧
      IsParetoEfficient φ U ∧ IsCompatibleV2 φ U ∧
      M '' Metric.ball (0 : Plane) (1 / 4 : ℝ) ⊆ U ∧
      ¬ IsViscositySubsolution φ.cornerEffHamiltonian (fun _ => 1)
        (M '' Metric.ball (0 : Plane) (1 / 4 : ℝ))
        (fun x => sharpnessLocalProfile R (M.symm x)) ∧
      (∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ 0 ∧
        TouchesFromAbove ψ (fun x => sharpnessLocalProfile R (M.symm x)) 0 ∧
        1 < φ.cornerEffHamiltonian (gradient ψ 0)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ))) →
        Filter.Eventually (fun sample => ∀ K : Set Plane, IsCompact K →
          K ⊆ M '' Metric.ball (0 : Plane) (1 / 4 : ℝ) →
          TendstoUniformlyOn (fun n => rescaledHeight φ n (X n sample))
            (fun x => sharpnessLocalProfile R (M.symm x)) atTop K) (MeasureTheory.ae P)

end ParetoPeeling
