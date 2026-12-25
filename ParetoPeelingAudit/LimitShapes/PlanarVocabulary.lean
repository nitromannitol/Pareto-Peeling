import ParetoPeelingAudit.LimitShapes.PlanarNormVocabulary

/-! Planar hulls, Poisson clouds, and the least finite-witness supersolution. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

universe u

namespace ParetoPeeling

def paretoHull (φ : PlanarNorm) (A : Set Plane) : Set Plane :=
  {x | ∀ y, y ≠ x → ∃ a ∈ A, φ (a - x) < φ (a - y)}

def peel (φ : PlanarNorm) (A : Set Plane) : ℕ → Set Plane
  | 0 => Set.univ
  | k + 1 => paretoHull φ (A ∩ interior (peel φ A k))

noncomputable def height (φ : PlanarNorm) (A : Set Plane) (x : Plane) : ℕ∞ :=
  {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)}.encard

noncomputable def heightReal (φ : PlanarNorm) (A : Set Plane) (x : Plane) : ℝ :=
  ((height φ A x).toNat : ℝ)

noncomputable def rescaledHeight (φ : PlanarNorm) (n : ℕ) (A : Set Plane) (x : Plane) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * heightReal φ A x

def IsParetoEfficient (φ : PlanarNorm) (U : Set Plane) : Prop :=
  interior (paretoHull φ (closure U)) = U

def IsConvexCone (Q : Set Plane) : Prop :=
  Convex ℝ Q ∧ (0 : Plane) ∈ Q ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ Q, c • x ∈ Q

def supportingCones (U : Set Plane) (x₀ : Plane) : Set (Set Plane) :=
  {Q | IsConvexCone Q ∧ x₀ ∈ (x₀ +ᵥ Q) ∩ closure U ∧ (x₀ +ᵥ Q) ∩ closure U ⊆ frontier U}

def IsCompatible (φ : PlanarNorm) (U : Set Plane) : Prop :=
  ∀ x₀ ∈ frontier U, ∃ Q ∈ supportingCones U x₀, ∃ p ∈ φ.cornerSet, φ.flatCone p ⊆ Q

structure IsPoissonPointProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Set Plane)
    (μ : Measure Plane) : Prop where
  /-- The count `N(B) = #(X ∩ B)` of a measurable set of finite mean measure is a random variable. -/
  measurable_encard_inter : ∀ B : Set Plane, MeasurableSet B → μ B < ∞ →
    Measurable fun ω => (X ω ∩ B).encard
  /-- The count `N(B)` has the Poisson law of mean `μ(B)`. -/
  hasLaw_encard_inter : ∀ B : Set Plane, MeasurableSet B → μ B < ∞ →
    HasLaw (fun ω => (X ω ∩ B).encard) ((poissonMeasure (μ B).toNNReal).map ((↑) : ℕ → ℕ∞)) P
  /-- The counts of finitely many pairwise disjoint measurable sets of finite mean measure are independent. -/
  iIndepFun_encard_inter : ∀ (k : ℕ) (B : Fin k → Set Plane), (∀ i, MeasurableSet (B i)) →
    (∀ i, μ (B i) < ∞) → Pairwise (Function.onFun Disjoint B) →
    iIndepFun (fun i ω => (X ω ∩ B i).encard) P

noncomputable def poissonIntensity (U : Set Plane) (g : Plane → ℝ) : Measure Plane :=
  (volume.restrict U).withDensity fun x => ENNReal.ofReal (g x)

def IsAdmissibleDensity (U : Set Plane) (f : Plane → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x ∈ U, f x ≤ C) ∧ (∀ x ∈ U, 0 < f x) ∧ ContinuousOn f U

open scoped ContDiff in
def IsSmoothTestFunctionAt (ψ : Plane → ℝ) (x₀ : Plane) : Prop :=
  ∃ V ∈ 𝓝 x₀, ContDiffOn ℝ ∞ ψ V

def TouchesFromAbove (ψ w : Plane → ℝ) (x₀ : Plane) : Prop :=
  ∃ r > 0, (∀ y ∈ Metric.closedBall x₀ r, w y ≤ ψ y) ∧ ψ x₀ = w x₀

def TouchesFromBelow (ψ v : Plane → ℝ) (x₀ : Plane) : Prop :=
  ∃ r > 0, (∀ y ∈ Metric.closedBall x₀ r, ψ y ≤ v y) ∧ ψ x₀ = v x₀

def IsViscositySubsolution (H f : Plane → ℝ) (U : Set Plane) (w : Plane → ℝ) : Prop :=
  UpperSemicontinuousOn w U ∧
    ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ → TouchesFromAbove ψ w x₀ →
      H (gradient ψ x₀) ≤ f x₀

def IsViscositySupersolution (H f : Plane → ℝ) (U : Set Plane) (v : Plane → ℝ) : Prop :=
  LowerSemicontinuousOn v U ∧
    ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ → TouchesFromBelow ψ v x₀ →
      f x₀ ≤ H (gradient ψ x₀)

def HasFiniteWitnessProperty (φ : PlanarNorm) (b : Plane → ℝ) : Prop :=
  ∀ F : Finset Plane, F.Nonempty → ∀ x ∈ interior (paretoHull φ (F : Set Plane)),
    ∃ z ∈ F, b z ≤ b x

def IsGeneralPeelingSupersolution (φ : PlanarNorm) (U : Set Plane)
    (f b : Plane → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x, b x ≤ C) ∧ (∀ x, 0 ≤ b x) ∧
    LowerSemicontinuous b ∧ (∀ x ∉ U, b x = 0) ∧
    IsViscositySupersolution φ.effHamiltonian f U b ∧
    HasFiniteWitnessProperty φ b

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

end ParetoPeeling
