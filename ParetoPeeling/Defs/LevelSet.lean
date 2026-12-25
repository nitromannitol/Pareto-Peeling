import ParetoPeeling.Defs.Viscosity

/-! # Level-set formulation (Section 1.5)

The objects of Section 1.5 "Level Set Formulation", used in the
statement of Corollary 1.3 (`cor:level-set`):

* `levelSetFunction u`: the function `v(x, t) = u(x) - t` of eq. `eq:arrival-time`, for `u` the
  "arrival time" function (the limit `ū` of Theorem 1.1);
* `levelSetOperator`, `IsLevelSetViscositySubsolution`, `IsLevelSetViscositySupersolution`,
  `IsLevelSetViscositySolution`: the parabolic level-set PDE `√f v_t + √(H̄_φ(Dv)) = 0` in `U × (0, ∞)` of
  eq. `eq:level-set`, in the Crandall-Ishii-Lions viscosity sense (the sense of the proof);
* `geometricFlow U u t`: the sets `E_t = {x ∈ U | v(x, t) > 0} = {x ∈ U | u(x) > t}` of eq. `eq:geometric-flow`;
* `normalVelocity`: the normal velocity `V = √(f⁻¹ H̄_φ(n))` of eq. `eq:normal-velocity`;
* `TendstoHausdorff`: convergence of sets in the Hausdorff metric.

The definitions are generic in the Hamiltonian `H : Plane → ℝ` (the paper's `H̄_φ`, `PlanarNorm.effHamiltonian`) and
the density `f : Plane → ℝ`.

Conventions (as in `ParetoPeeling.Defs.Viscosity`).
* Space-time is `Plane × ℝ` with points `z = (x, t)`; its metric is the max of the distances of the components, so
  `Metric.closedBall z₀ r` is a closed cylinder `B(x₀, r) × [t₀ - r, t₀ + r]`. Any basis of neighborhoods gives the
  same notion of touching.
* A test function "defined in a neighborhood of `(x₀, t₀)`" is a total `ψ : Plane × ℝ → ℝ` that is `C^∞` on a
  neighborhood of `(x₀, t₀)`. Its spatial gradient `Dψ(x₀, t₀)` is `gradient (fun x => ψ (x, t₀)) x₀` and its time
  derivative `ψ_t(x₀, t₀)` is `deriv (fun t => ψ (x₀, t)) t₀`; both are true derivatives, since `ψ` is
  differentiable at `(x₀, t₀)`.
* The square roots in eq. `eq:level-set` and eq. `eq:normal-velocity` are `Real.sqrt`, which sends negative numbers
  to the junk value `0`. This value is never hit for the paper's data: `H̄_φ ≥ 0` (`zero_le_effHamiltonian`) and
  `f > 0` in `U` (the standing assumption, `IsAdmissibleDensity`). Likewise `(f x)⁻¹` is only evaluated
  at points of `U`, where `f x > 0`.
-/

open scoped ContDiff InnerProductSpace Topology ENNReal
open Filter Set

namespace ParetoPeeling

/-! ## The arrival time and the level-set function (eq. `eq:arrival-time`) -/

/-- The **level-set function** of the arrival time `u` (eq. `eq:arrival-time`):
`v(x, t) = u(x) - t`. The paper considers it in `U × (0, ∞)`; the formula is taken on all of
`ℝ² × ℝ`. -/
def levelSetFunction (u : Plane → ℝ) (z : Plane × ℝ) : ℝ :=
  u z.1 - z.2

@[simp] lemma levelSetFunction_apply (u : Plane → ℝ) (x : Plane) (t : ℝ) :
    levelSetFunction u (x, t) = u x - t := rfl

/-! ## The level-set PDE (eq. `eq:level-set`) -/

/-- The parabolic domain `U × (0, ∞)` of eq. `eq:level-set`. -/
def spaceTimeDomain (U : Set Plane) : Set (Plane × ℝ) :=
  U ×ˢ Ioi (0 : ℝ)

/-- `ψ` is a smooth function defined in a neighborhood of `z₀ = (x₀, t₀)` (the space-time analogue of
`IsSmoothTestFunctionAt`, Definition 4.1): it is `C^∞` on some neighborhood of `z₀`. -/
def IsSpaceTimeTestFunctionAt (ψ : Plane × ℝ → ℝ) (z₀ : Plane × ℝ) : Prop :=
  ∃ V ∈ 𝓝 z₀, ContDiffOn ℝ ∞ ψ V

/-- The spatial gradient `Dψ(x₀, t₀)` of `ψ : ℝ² × ℝ → ℝ`: the gradient of `x ↦ ψ(x, t₀)` at `x₀`. -/
noncomputable def spatialGradient (ψ : Plane × ℝ → ℝ) (z : Plane × ℝ) : Plane :=
  gradient (fun x => ψ (x, z.2)) z.1

/-- The time derivative `ψ_t(x₀, t₀)` of `ψ : ℝ² × ℝ → ℝ`: the derivative of `t ↦ ψ(x₀, t)` at `t₀`. -/
noncomputable def timeDerivative (ψ : Plane × ℝ → ℝ) (z : Plane × ℝ) : ℝ :=
  deriv (fun t => ψ (z.1, t)) z.2

/-- "`ψ` touches `w` from above at `z₀`" in space-time (as `TouchesFromAbove`): there is
`r > 0` such that `ψ ≥ w` in the closed ball of radius `r` about `z₀` and `ψ(z₀) = w(z₀)`. -/
def SpaceTimeTouchesFromAbove (ψ w : Plane × ℝ → ℝ) (z₀ : Plane × ℝ) : Prop :=
  ∃ r > 0, (∀ z ∈ Metric.closedBall z₀ r, w z ≤ ψ z) ∧ ψ z₀ = w z₀

/-- "`ψ` touches `w` from below at `z₀`" in space-time (as `TouchesFromBelow`): there is
`r > 0` such that `ψ ≤ w` in the closed ball of radius `r` about `z₀` and `ψ(z₀) = w(z₀)`. -/
def SpaceTimeTouchesFromBelow (ψ w : Plane × ℝ → ℝ) (z₀ : Plane × ℝ) : Prop :=
  ∃ r > 0, (∀ z ∈ Metric.closedBall z₀ r, ψ z ≤ w z) ∧ ψ z₀ = w z₀

/-- The left side of eq. `eq:level-set` at the point `x`, time
derivative `a = v_t` and spatial gradient `p = Dv`: `√(f(x)) a + √(H(p))`, with `H = H̄_φ`. It is nondecreasing in
`a`, so eq. `eq:level-set` is a parabolic equation in the sense of Crandall-Ishii-Lions. -/
noncomputable def levelSetOperator (H f : Plane → ℝ) (x : Plane) (a : ℝ) (p : Plane) : ℝ :=
  Real.sqrt (f x) * a + Real.sqrt (H p)

/-- Viscosity subsolution of the level-set PDE eq. `eq:level-set`, `√f v_t + √(H(Dv)) ≤ 0` in `U × (0, ∞)`
("viscosity solution of eq:level-set"), in the sense of
Crandall-Ishii-Lions: `w` is upper semicontinuous on `U × (0, ∞)` and, for each `z₀ = (x₀, t₀) ∈ U × (0, ∞)` and each
smooth `ψ` defined in a neighborhood of `z₀` touching `w` from above at `z₀`,
`√(f(x₀)) ψ_t(z₀) + √(H(Dψ(z₀))) ≤ 0`. -/
def IsLevelSetViscositySubsolution (H f : Plane → ℝ) (U : Set Plane) (w : Plane × ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn w (spaceTimeDomain U) ∧
    ∀ z₀ ∈ spaceTimeDomain U, ∀ ψ : Plane × ℝ → ℝ, IsSpaceTimeTestFunctionAt ψ z₀ →
      SpaceTimeTouchesFromAbove ψ w z₀ →
        levelSetOperator H f z₀.1 (timeDerivative ψ z₀) (spatialGradient ψ z₀) ≤ 0

/-- Viscosity supersolution of the level-set PDE eq. `eq:level-set`, `√f v_t + √(H(Dv)) ≥ 0` in `U × (0, ∞)`,
in the sense of Crandall-Ishii-Lions: `v` is lower semicontinuous on
`U × (0, ∞)` and, for each `z₀ = (x₀, t₀) ∈ U × (0, ∞)` and each smooth `ψ` defined in a neighborhood of `z₀` touching
`v` from below at `z₀`, `√(f(x₀)) ψ_t(z₀) + √(H(Dψ(z₀))) ≥ 0`. -/
def IsLevelSetViscositySupersolution (H f : Plane → ℝ) (U : Set Plane) (v : Plane × ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn v (spaceTimeDomain U) ∧
    ∀ z₀ ∈ spaceTimeDomain U, ∀ ψ : Plane × ℝ → ℝ, IsSpaceTimeTestFunctionAt ψ z₀ →
      SpaceTimeTouchesFromBelow ψ v z₀ →
        0 ≤ levelSetOperator H f z₀.1 (timeDerivative ψ z₀) (spatialGradient ψ z₀)

/-- Viscosity solution of the level-set PDE eq. `eq:level-set`, `√f v_t + √(H(Dv)) = 0` in `U × (0, ∞)`:
`v` is continuous on `U × (0, ∞)` and is both a viscosity
subsolution and a viscosity supersolution there. -/
def IsLevelSetViscositySolution (H f : Plane → ℝ) (U : Set Plane) (v : Plane × ℝ → ℝ) : Prop :=
  ContinuousOn v (spaceTimeDomain U) ∧ IsLevelSetViscositySubsolution H f U v ∧
    IsLevelSetViscositySupersolution H f U v

/-! ## The geometric flow and its normal velocity -/

/-- The sets `E_t` of eq. `eq:geometric-flow`:
`E_t = {x ∈ U | v(x, t) > 0}`, with `v = levelSetFunction u` the function of eq. `eq:arrival-time`. The second
printed expression `{x ∈ U | u(x) > t}` is `geometricFlow_eq`. -/
def geometricFlow (U : Set Plane) (u : Plane → ℝ) (t : ℝ) : Set Plane :=
  {x ∈ U | 0 < levelSetFunction u (x, t)}

/-- The second expression of eq. `eq:geometric-flow`: `E_t = {x ∈ U | u(x) > t}`. -/
lemma geometricFlow_eq (U : Set Plane) (u : Plane → ℝ) (t : ℝ) :
    geometricFlow U u t = {x ∈ U | t < u x} := by
  ext x
  simp [geometricFlow, sub_pos]

/-- The **normal velocity** of eq. `eq:normal-velocity` at a point `x`
of the front `∂E_t` with unit normal `n = n_{∂E_t}(x)`: `V = √(f(x)⁻¹ H(n))`, with `H = H̄_φ`.

The paper writes `V_{∂E_t} = √(f⁻¹ H̄_φ(n_{∂E_t}))`, a function of the point (through `f`) and of the normal; the
orientation of `n` is irrelevant for `H = H̄_φ`, which is even. -/
noncomputable def normalVelocity (H f : Plane → ℝ) (x n : Plane) : ℝ :=
  Real.sqrt ((f x)⁻¹ * H n)

/-! ## Hausdorff convergence -/

/-- Convergence of a sequence of sets `K n → K` "in the Hausdorff metric" (Corollary 1.3):
the Hausdorff distance `d_H(K n, K)` tends to `0`.

The extended Hausdorff distance `Metric.hausdorffEDist` is used, valued in `[0, ∞]`: the real-valued
`Metric.hausdorffDist` has the junk value `0` when one set is empty and the other is not (or when they are at infinite
Hausdorff distance), which would make, e.g., nonempty sets converge to `∅`. With `hausdorffEDist`, `d_H(∅, ∅) = 0` and
`d_H(K, ∅) = ∞` for nonempty `K`. The paper applies the notion to closed sets (closures of peels and of `E_t`). -/
def TendstoHausdorff (K : ℕ → Set Plane) (K₀ : Set Plane) : Prop :=
  Tendsto (fun n => Metric.hausdorffEDist (K n) K₀) atTop (𝓝 0)

end ParetoPeeling
