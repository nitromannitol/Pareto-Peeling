import ParetoPeeling.Defs.Pareto
import ParetoPeeling.Defs.HigherDim

/-!
# Section 8: further remarks and some open problems (statements)

Statements of the numbered results of Section 8 of the paper, one
`def <Name>Stmt : Prop` each, with their printed numbers:
* `Thm82ConvexHullStmt` — Theorem 8.2 (`theorem:convergence-to-convex-hull`), attributed to
  Thisse-Ward-Wendell 1984, Theorem 5; the paper deduces it from Theorem 2.1.

Theorem 8.1 (`theorem:l-inf-convergence`) is stated below as `Thm81LInfConvergenceStmt`.

Definitions introduced here: regular polygon unit balls (`PlanarNorm.IsRegularPolygonBall`, the norms `φ_k`)
and the inner `δ`-neighbourhood `B_δ^-` (`innerNbhd`).

**Reported issues (Theorem 8.2).**
* In the printed text: "the norm with unit ball given by a regular `k`-gon" is a norm only for even `k` (a regular polygon
  with an odd number of vertices is not symmetric about its centre, while the unit ball of a norm is symmetric about `0`).
  The statement quantifies over all norms whose unit ball is a regular `k`-gon, so odd `k` is vacuous.
* In the printed text: unbalanced parenthesis in `\inte(B_{\delta}^-(\conv(A))`; read as `int(B_δ^-(conv(A)))`.
* The paper fixes one norm `φ_k` per `k` without specifying its size or orientation; the statement takes every such
  norm, with `k₀` depending on `A` and `δ` only (equivalent, by a choice argument, to the claim for every family
  `(φ_k)`). The size is irrelevant: `𝒫` is invariant under `φ ↦ cφ`, `c > 0`.
-/

open scoped Pointwise

namespace ParetoPeeling

namespace PlanarNorm

/-- The unit ball `{φ ≤ 1}` is a regular `k`-gon (`φ_k` "denote[s] the
norm with unit ball given by a regular `k`-gon"): it is the convex hull of the `k` points
`c + r (cos(θ + 2πj/k), sin(θ + 2πj/k))`, `j = 0, …, k - 1`, for some centre `c`, radius `r > 0` and angle `θ`.

No such norm exists for `k ≤ 2` (the hull has empty interior) or for odd `k` (the hull is not symmetric about any
point, while `{φ ≤ 1}` is symmetric about `0`); for even `k ≥ 4` one has `c = 0`. -/
def IsRegularPolygonBall (φ : PlanarNorm) (k : ℕ) : Prop :=
  ∃ (c : Plane) (r : ℝ), 0 < r ∧ ∃ θ : ℝ,
    {x : Plane | φ x ≤ 1} = convexHull ℝ (Set.range fun j : Fin k =>
      c + r • pt (Real.cos (θ + 2 * Real.pi * j / k)) (Real.sin (θ + 2 * Real.pi * j / k)))

end PlanarNorm

/-- The inner `δ`-neighbourhood `B_δ^-(X) = {y ∈ X | B(y, δ) ⊆ X}` of a set `X ⊆ ℝ²`.
`B(y, δ)` is the closed Euclidean ball `Metric.closedBall y δ`
(convention of `ParetoPeeling.Defs.Plane`). -/
def innerNbhd (δ : ℝ) (X : Set Plane) : Set Plane :=
  {y ∈ X | Metric.closedBall y δ ⊆ X}

/-- **Theorem 8.2** (`theorem:convergence-to-convex-hull`; cited as
"Theorem 5 in [TWW84]", the proof says "a version of this result was proved in [TWW84] and the result
as stated may be deduced directly from Theorem 2.1"): for each finite `A ⊆ ℝ²`,
* for each sufficiently small `δ > 0` there is `k₀(A, δ)` such that
  `int(B_δ^-(conv(A))) ⊆ int(𝒫_k(A)) ⊆ int(conv(A))` for all `k ≥ k₀`, and
* in particular, for `k` sufficiently large, `∂𝒫_k(A) ∩ A = ∂conv(A) ∩ A`,

where `𝒫_k` is the Pareto hull with respect to a norm `φ_k` whose unit ball is a regular `k`-gon
(`PlanarNorm.IsRegularPolygonBall`), `B_δ^-` is the inner `δ`-neighbourhood (`innerNbhd`) and `∂` the topological
boundary (`frontier`).

Reading (see the module docstring): every norm `φ_k` with a regular `k`-gon as unit ball is allowed, `k₀` does not
depend on its choice; odd `k` is vacuous. "Sufficiently small `δ`" is `∃ δ₀ > 0, ∀ δ ∈ (0, δ₀)`. -/
def Thm82ConvexHullStmt : Prop :=
  ∀ A : Set Plane, A.Finite →
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ φ : PlanarNorm, φ.IsRegularPolygonBall k →
        interior (innerNbhd δ (convexHull ℝ A)) ⊆ interior (paretoHull φ A) ∧
          interior (paretoHull φ A) ⊆ interior (convexHull ℝ A)) ∧
    (∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ φ : PlanarNorm, φ.IsRegularPolygonBall k →
      frontier (paretoHull φ A) ∩ A = frontier (convexHull ℝ A) ∩ A)

universe u

/-- **Theorem 8.1** (`theorem:l-inf-convergence`):
a dimension-dependent positive constant gives the stated Dirichlet
problem and almost-sure uniform convergence of the rescaled ℓ∞ Pareto heights.
The sign and coordinate index select all `2d` cones; their extremal directions are
represented by the vertices of the corresponding cube facet. Uniqueness is on `closure U`. -/
def Thm81LInfConvergenceStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧
    ∀ U : Set (HigherDim.Space d), IsOpen U → Bornology.IsBounded U →
      HigherDim.IsParetoEfficient HigherDim.linfNorm U →
      ∃ u : HigherDim.Space d → ℝ,
        HigherDim.IsViscositySolutionDirichlet HigherDim.linfHamiltonian c U u ∧
        (∀ v : HigherDim.Space d → ℝ,
          HigherDim.IsViscositySolutionDirichlet HigherDim.linfHamiltonian c U v →
            Set.EqOn v u (closure U)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure P] (X : ℕ → Ω → Set (HigherDim.Space d)),
          (∀ n : ℕ, HigherDim.IsPoissonPointProcess P (X n) (HigherDim.poissonIntensity U n)) →
          ∀ᵐ sample ∂P, TendstoUniformlyOn
            (fun n => HigherDim.rescaledHeight HigherDim.linfNorm n (X n sample)) u
            Filter.atTop (closure U)

end ParetoPeeling
