import ParetoPeeling.Defs.Poisson
import ParetoPeeling.Defs.Viscosity

/-! # Higher-dimensional Pareto peeling and the ℓ∞ equation

Definitions for the paper. The ambient Euclidean
structure supplies gradients, Lebesgue measure and topology; the peeling norm is separate.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff InnerProductSpace ENNReal NNReal Topology

namespace ParetoPeeling.HigherDim

/-- Euclidean `d`-space, with its standard coordinates and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Pareto hull with respect to a norm function, by the formula. -/
def paretoHull {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) : Set (Space d) :=
  {x | ∀ y, y ≠ x → ∃ a ∈ A, φ (a - x) < φ (a - y)}

/-- Pareto hull peeling, with `E₀` set to the whole space. -/
def peel {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) : ℕ → Set (Space d)
  | 0 => Set.univ
  | k + 1 => paretoHull φ (A ∩ interior (peel φ A k))

/-- Height, the number of peeling interiors containing the point. -/
noncomputable def height {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) (x : Space d) : ℕ∞ :=
  {k : ℕ | 1 ≤ k ∧ x ∈ interior (peel φ A k)}.encard

/-- Real height; for finite point sets the extended-natural height is finite. -/
noncomputable def heightReal {d : ℕ} (φ : Space d → ℝ) (A : Set (Space d)) (x : Space d) : ℝ :=
  ((height φ A x).toNat : ℝ)

/-- Rescaling `n^(-1/d) u_n`. -/
noncomputable def rescaledHeight {d : ℕ} (φ : Space d → ℝ) (n : ℕ)
    (A : Set (Space d)) (x : Space d) : ℝ :=
  (n : ℝ) ^ (-(1 / (d : ℝ))) * heightReal φ A x

/-- Pareto efficiency with respect to `φ`. -/
def IsParetoEfficient {d : ℕ} (φ : Space d → ℝ) (U : Set (Space d)) : Prop :=
  interior (paretoHull φ (closure U)) = U

/-- The ℓ∞ norm on coordinates, distinct from the ambient Euclidean norm. -/
noncomputable def linfNorm {d : ℕ} (x : Space d) : ℝ := ‖WithLp.ofLp x‖

/-- The cone `Q_k^+` (`s = true`) or `Q_k^-` (`s = false`). -/
noncomputable def linfCone {d : ℕ} (k : Fin d) (s : Bool) : Set (Space d) :=
  {x | (if s then x k else -x k) = linfNorm x}

/-- A vertex of `[-1,1]^d`, fixing a representative of each extremal ray. -/
noncomputable def cubeVertex {d : ℕ} (ε : Fin d → Bool) : Space d :=
  WithLp.toLp 2 (fun j => if ε j then 1 else -1)

/-- Cube-normalized representatives of the extremal rays of `Q_k^s`. -/
noncomputable def linfExtremeDirections {d : ℕ} (k : Fin d) (s : Bool) : Set (Space d) :=
  {v | ∃ ε : Fin d → Bool, ε k = s ∧ v = cubeVertex ε}

/-- The ℓ∞ Hamiltonian: for each signed facet use all its cube vertices,
then take the maximum over the `2d` cones. Cube vertices normalize the extremal directions. -/
noncomputable def linfHamiltonian {d : ℕ} (p : Space d) : ℝ :=
  sSup (Set.range fun ks : Fin d × Bool =>
    ∏ ε ∈ (Finset.univ.filter fun ε : Fin d → Bool => ε ks.1 = ks.2),
      ⟪p, cubeVertex ε⟫_ℝ)

/-- Poisson process by finite counts and independent counts, as in `Defs/Poisson.lean`,
now in `d` dimensions. -/
structure IsPoissonPointProcess {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Set (Space d)) (μ : Measure (Space d)) : Prop where
  measurable_encard_inter : ∀ B : Set (Space d), MeasurableSet B → μ B < (⊤ : ℝ≥0∞) →
    Measurable fun sample => (X sample ∩ B).encard
  hasLaw_encard_inter : ∀ B : Set (Space d), MeasurableSet B → μ B < (⊤ : ℝ≥0∞) →
    HasLaw (fun sample => (X sample ∩ B).encard) ((poissonMeasure (μ B).toNNReal).map ((↑) : ℕ → ℕ∞)) P
  iIndepFun_encard_inter : ∀ (k : ℕ) (B : Fin k → Set (Space d)), (∀ i, MeasurableSet (B i)) →
    (∀ i, μ (B i) < (⊤ : ℝ≥0∞)) → Pairwise (Function.onFun Disjoint B) →
    iIndepFun (fun i sample => (X sample ∩ B i).encard) P

/-- Intensity `n` on `U` with respect to `d`-dimensional Lebesgue measure. -/
noncomputable def poissonIntensity {d : ℕ} (U : Set (Space d)) (n : ℕ) : Measure (Space d) :=
  (volume.restrict U).withDensity fun _ => ENNReal.ofReal (n : ℝ)

/-- A smooth test function in a neighborhood of `x` (Definition 4.1). -/
def IsSmoothTestFunctionAt {d : ℕ} (ψ : Space d → ℝ) (x : Space d) : Prop :=
  ∃ V ∈ 𝓝 x, ContDiffOn ℝ (∞ : ℕ∞ω) ψ V

/-- Viscosity subsolution, in the sense of Definition 4.1(i). -/
def IsViscositySubsolution {d : ℕ} (H : Space d → ℝ) (c : ℝ)
    (U : Set (Space d)) (w : Space d → ℝ) : Prop :=
  UpperSemicontinuousOn w U ∧
    ∀ x ∈ U, ∀ ψ : Space d → ℝ, IsSmoothTestFunctionAt ψ x →
      (∃ r > 0, (∀ y ∈ Metric.closedBall x r, w y ≤ ψ y) ∧ ψ x = w x) →
      H (gradient ψ x) ≤ c

/-- Viscosity supersolution, in the sense of Definition 4.1(ii). -/
def IsViscositySupersolution {d : ℕ} (H : Space d → ℝ) (c : ℝ)
    (U : Set (Space d)) (w : Space d → ℝ) : Prop :=
  LowerSemicontinuousOn w U ∧
    ∀ x ∈ U, ∀ ψ : Space d → ℝ, IsSmoothTestFunctionAt ψ x →
      (∃ r > 0, (∀ y ∈ Metric.closedBall x r, ψ y ≤ w y) ∧ ψ x = w x) →
      c ≤ H (gradient ψ x)

/-- Continuous viscosity solution in `U` (Definition 4.1(iii)). -/
def IsViscositySolution {d : ℕ} (H : Space d → ℝ) (c : ℝ)
    (U : Set (Space d)) (w : Space d → ℝ) : Prop :=
  ContinuousOn w U ∧ IsViscositySubsolution H c U w ∧ IsViscositySupersolution H c U w

/-- Continuous viscosity solution of the zero Dirichlet problem (Definition 4.2). -/
def IsViscositySolutionDirichlet {d : ℕ} (H : Space d → ℝ) (c : ℝ)
    (U : Set (Space d)) (w : Space d → ℝ) : Prop :=
  ContinuousOn w (closure U) ∧ IsViscositySolution H c U w ∧ ∀ x ∈ frontier U, w x = 0

end ParetoPeeling.HigherDim
