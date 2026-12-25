import Mathlib

/-! Higher-dimensional peeling, Poisson clouds, and viscosity inequalities. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

universe u

namespace ParetoPeeling.HigherDim

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def paretoHull {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) : Set (Space d) :=
  {x | ∀ y, y ≠ x → ∃ a ∈ A, φ (a - x) < φ (a - y)}

def peel {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) : ℕ → Set (Space d)
  | 0 => Set.univ
  | k + 1 => paretoHull φ (A ∩ interior (peel φ A k))

noncomputable def height {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) (x : Space d) : ℕ∞ :=
  {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)}.encard

noncomputable def heightReal {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) (x : Space d) : ℝ :=
  ((height φ A x).toNat : ℝ)

noncomputable def rescaledHeight {d : ℕ} (φ : Space d → ℝ) (n : ℕ)
    (A : Set (Space d)) (x : Space d) : ℝ :=
  (n : ℝ) ^ (-(1 / (d : ℝ))) * heightReal φ A x

def IsParetoEfficient {d : ℕ} (φ : Space d → ℝ) (U : Set (Space d)) : Prop :=
  interior (paretoHull φ (closure U)) = U

noncomputable def linfNorm {d : ℕ} (x : Space d) : ℝ := ‖WithLp.ofLp x‖

noncomputable def linfCone {d : ℕ} (k : Fin d) (s : Bool) : Set (Space d) :=
  {x | (if s then x k else -x k) = linfNorm x}

structure IsPoissonPointProcess {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Set (Space d)) (μ : Measure (Space d)) : Prop where
  measurable_encard_inter : ∀ B : Set (Space d), MeasurableSet B → μ B < (⊤ : ℝ≥0∞) →
    Measurable fun sample => (X sample ∩ B).encard
  hasLaw_encard_inter : ∀ B : Set (Space d), MeasurableSet B → μ B < (⊤ : ℝ≥0∞) →
    HasLaw (fun sample => (X sample ∩ B).encard) ((poissonMeasure (μ B).toNNReal).map ((↑) : ℕ → ℕ∞)) P
  iIndepFun_encard_inter : ∀ (k : ℕ) (B : Fin k → Set (Space d)), (∀ i, MeasurableSet (B i)) →
    (∀ i, μ (B i) < (⊤ : ℝ≥0∞)) → Pairwise (Function.onFun Disjoint B) →
    iIndepFun (fun i sample => (X sample ∩ B i).encard) P

noncomputable def poissonIntensity {d : ℕ} (U : Set (Space d)) (n : ℕ) : Measure (Space d) :=
  (volume.restrict U).withDensity fun _ => ENNReal.ofReal (n : ℝ)

open scoped ContDiff in
def IsSmoothTestFunctionAt {d : ℕ} (ψ : Space d → ℝ) (x : Space d) : Prop :=
  ∃ V ∈ 𝓝 x, ContDiffOn ℝ (∞ : ℕ∞ω) ψ V

def IsViscositySubsolution {d : ℕ} (H : Space d → ℝ) (c : ℝ)
    (U : Set (Space d)) (w : Space d → ℝ) : Prop :=
  UpperSemicontinuousOn w U ∧
    ∀ x ∈ U, ∀ ψ : Space d → ℝ, IsSmoothTestFunctionAt ψ x →
      (∃ r > 0, (∀ y ∈ Metric.closedBall x r, w y ≤ ψ y) ∧ ψ x = w x) →
      H (gradient ψ x) ≤ c

def IsViscositySupersolution {d : ℕ} (H : Space d → ℝ) (c : ℝ)
    (U : Set (Space d)) (w : Space d → ℝ) : Prop :=
  LowerSemicontinuousOn w U ∧
    ∀ x ∈ U, ∀ ψ : Space d → ℝ, IsSmoothTestFunctionAt ψ x →
      (∃ r > 0, (∀ y ∈ Metric.closedBall x r, ψ y ≤ w y) ∧ ψ x = w x) →
      c ≤ H (gradient ψ x)

end ParetoPeeling.HigherDim
