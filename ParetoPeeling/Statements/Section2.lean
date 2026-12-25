import ParetoPeeling.Defs.Norm
import ParetoPeeling.Defs.Pareto

/-! # Statements of Section 2 (Preliminaries on Pareto hulls and the effective Hamiltonian)

One `def <Name>Stmt : Prop` per numbered result of Section 2 of the paper,
quantified over every norm `φ : PlanarNorm` and every finite / compact `A` exactly as printed:

* `Prop21DPPStmt` — Proposition 2.1 (`prop:dpp`), the dynamic programming principle;
* `Thm21DurierStmt` — Theorem 2.1 (`thm:cone_efficient`), cited (Durier-Michelot);
* `Cor21Stmt` — Corollary 2.1 (`cor:-constrained-convex-hull`);
* `Cor22ThisseStmt` — Corollary 2.2 (unlabeled), cited (Thisse-Ward-Wendell);
* `Prop22Stmt` — Proposition 2.2 (`prop:formula_thing`);
* `Prop23KeyDualityStmt` — Proposition 2.3 (`prop:key-duality`);
* `Prop24NoncoerciveStmt` — Proposition 2.4 (`prop:noncoercive`);
* `Lemma22LocalBoundednessStmt` — Lemma 2.2 (`lemma:local-boundedness`);
* `Lemma22LocalBoundednessCorrectedStmt` — support statement for the proof of Prop 2.5 (Lemma 2.2 with the angle
  `θ₀(p)` that the proof derives), not a numbered result;
* `Prop25Stmt` — Proposition 2.5 (`prop:hj-finite-set`);
* `Prop26ContinuityStmt` — Proposition 2.6 (unlabeled);
* `Lemma23AffineInvarianceStmt` — Lemma 2.3 (`lemma:affine-invariance`), corrected form (norm
  `φ ∘ L⁻¹`); the printed form `Lemma23AffineInvariancePrintedStmt` is refuted in Lean;
* `Cor23AffineStmt` — Corollary 2.3 (`cor:affine_invariance`), corrected form; the printed form
  `Cor23AffinePrintedStmt` is refuted in Lean.

Definitions introduced here: the dual cones `Q_p^*` (`PlanarNorm.flatDualCone`), the dual bases
`(v_p^*, w_p^*)` (`PlanarNorm.dualFlatV`, `PlanarNorm.dualFlatW`) and the norm `φ ∘ L`
(`PlanarNorm.compLinearEquiv`).

Height functions are `ℕ∞`-valued (`ParetoPeeling.height`), so the suprema and infima of the dynamic programming
principle are taken in the complete lattice `ℕ∞` and no junk value is hit.

**Reported issues.**
* Lemma 2.3 and Corollary 2.3 are false as printed with the norm `φ ∘ L`
  (`Lemma23AffineInvariancePrintedStmt`, `Cor23AffinePrintedStmt`; refuted by
  `Lemma23Counterexample.not_lemma23AffineInvariancePrintedStmt` and `...not_cor23AffinePrintedStmt`); the
  corrected statements `Lemma23AffineInvarianceStmt` and `Cor23AffineStmt` use `φ ∘ L⁻¹`. Counterexample:
  `φ = ℓ¹`, `A = {(±1, ±2)}`, `x = 0`, `L` the rotation by `π/8` or the map `(x₁, x₂) ↦ (2x₁ - x₂, x₁ + 2x₂)`.
* In the printed text: the second branch of `eq:pareto-peeling-dpp` reads `u(y)`; it is read as `u_A(y)`.
* Lemma 2.2: with the printed `θ(p) = (π - arcsin(w_p × v_p))/2 ≥ π/4` the bound is true but weaker than the one
  the proof derives (`θ₀(p) = (π - arccos⟨w_p, v_p⟩)/2`), and the proof of Proposition 2.5 needs
  `θ₀`; the statement of Proposition 2.5 is unaffected.
-/

open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

namespace PlanarNorm

variable (φ : PlanarNorm)

/-- The dual cone `Q_p^* = ⋂_{v ∈ Q_p} {ξ ∈ ℝ² | ⟨ξ, v⟩ ≤ 0}` of the flat cone `Q_p`. -/
def flatDualCone (p : Plane) : Set Plane :=
  ⋂ v ∈ φ.flatCone p, {ξ | ⟪ξ, v⟫_ℝ ≤ 0}

/-- The pair `(v_p^*, w_p^*)` of dual bases, chosen among the pairs
satisfying `⟨v_p^*, v_p⟩ = ⟨w_p^*, w_p⟩ = 1` and `⟨v_p^*, w_p⟩ = ⟨w_p^*, v_p⟩ = 0`; it is `(0, 0)` when there is no
such pair. Such a pair exists, and is unique, whenever `{w_p, v_p}` is a basis, which the paper asserts for every
`p ∈ 𝒩*`; this is a claim, not part of the definition. -/
noncomputable def dualFlatBasis (p : Plane) : Plane × Plane :=
  open Classical in
  if h : ∃ vw : Plane × Plane, ⟪vw.1, φ.flatV p⟫_ℝ = 1 ∧ ⟪vw.2, φ.flatW p⟫_ℝ = 1 ∧
      ⟪vw.1, φ.flatW p⟫_ℝ = 0 ∧ ⟪vw.2, φ.flatV p⟫_ℝ = 0 then h.choose else (0, 0)

/-- The vector `v_p^*` of the dual basis:
`⟨v_p^*, v_p⟩ = 1`, `⟨v_p^*, w_p⟩ = 0`. -/
noncomputable def dualFlatV (p : Plane) : Plane := (φ.dualFlatBasis p).1

/-- The vector `w_p^*` of the dual basis:
`⟨w_p^*, w_p⟩ = 1`, `⟨w_p^*, v_p⟩ = 0`. -/
noncomputable def dualFlatW (p : Plane) : Plane := (φ.dualFlatBasis p).2

/-- The norm `φ ∘ L` for a bijective linear map `L : ℝ² → ℝ²` (where the
Pareto hull `𝒫_L` is taken with respect to it). -/
noncomputable def compLinearEquiv (L : Plane ≃ₗ[ℝ] Plane) : PlanarNorm where
  toSeminorm := φ.toSeminorm.comp (L : Plane →ₗ[ℝ] Plane)
  eq_zero_of_map_eq_zero' _ h := L.map_eq_zero_iff.mp (φ.eq_zero_of_map_eq_zero h)

lemma compLinearEquiv_apply (L : Plane ≃ₗ[ℝ] Plane) (x : Plane) : φ.compLinearEquiv L x = φ (L x) := rfl

end PlanarNorm

/-- **Proposition 2.1** (`prop:dpp`): for `A ⊆ ℝ²`
finite, the height function `u_A` satisfies the dynamic programming principle `eq:pareto-peeling-dpp`

`u_A(x) = min {inf_{p ∈ 𝒩*} sup_{y ∈ x + int(Q_p)} u_A(y) + 1_A(y), inf_{q ∈ ℰ} sup_{y ∈ x + int(H_{q^⊥})} u_A(y) + 1_A(y)}`
for every `x`, and, if `φ` is polyhedral, its simplification `eq:polyhedral-dpp`
`u_A(x) = min_{p ∈ 𝒩*} sup_{y ∈ x + int(Q_p)} u_A(y) + 1_A(y)`.

The printed second branch reads `u(y)`; it is the height function `u_A` of the proposition.
Suprema and infima are taken in `ℕ∞` (an empty infimum is `⊤`); the `min` of the polyhedral form is a minimum,
written `IsLeast`. -/
def Prop21DPPStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite →
    (∀ x : Plane, height φ A x =
      min (⨅ p ∈ φ.cornerSet, ⨆ y ∈ x +ᵥ interior (φ.flatCone p),
              (height φ A y + A.indicator (fun _ => (1 : ℕ∞)) y))
          (⨅ q ∈ φ.extremeSet, ⨆ y ∈ x +ᵥ interior (halfspace (perp q)),
              (height φ A y + A.indicator (fun _ => (1 : ℕ∞)) y))) ∧
    (φ.IsPolyhedral → ∀ x : Plane,
      IsLeast ((fun p => ⨆ y ∈ x +ᵥ interior (φ.flatCone p),
          (height φ A y + A.indicator (fun _ => (1 : ℕ∞)) y)) '' φ.cornerSet) (height φ A x))

/-- **Theorem 2.1** (`thm:cone_efficient`; cited: Durier-Michelot
1986, Remark 2.1 and Theorem 4.1, with Durier 1987, Proposition 2.5): for `A ⊆ ℝ²` compact,
`x ∈ int(𝒫(A))` iff `A ∩ (x + int(Q_p)) ≠ ∅` for every `p ∈ 𝒩*` and `A ∩ (x + int(H_{q^⊥})) ≠ ∅` for every
`q ∈ ℰ`; if `φ` is polyhedral, iff `A ∩ (x + int(Q_p)) ≠ ∅` for every `p ∈ 𝒩*`. -/
def Thm21DurierStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), IsCompact A →
    (∀ x : Plane, x ∈ interior (paretoHull φ A) ↔
      ((∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅) ∧
        (∀ q ∈ φ.extremeSet, A ∩ (x +ᵥ interior (halfspace (perp q))) ≠ ∅))) ∧
    (φ.IsPolyhedral → ∀ x : Plane, x ∈ interior (paretoHull φ A) ↔
      (∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅))

/-- **Corollary 2.1** (`cor:-constrained-convex-hull`):
for `A ⊆ ℝ²` compact and `x ∈ ℝ²`, `x ∈ int(𝒫(A))` iff
(i) `A ∩ (x + int(Q_p)) ≠ ∅` for each `p ∈ 𝒩*` and (ii) `x ∈ int(conv(A))`. -/
def Cor21Stmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), IsCompact A → ∀ x : Plane,
    x ∈ interior (paretoHull φ A) ↔
      ((∀ p ∈ φ.cornerSet, A ∩ (x +ᵥ interior (φ.flatCone p)) ≠ ∅) ∧
        x ∈ interior (convexHull ℝ A))

/-- **Corollary 2.2** (unlabeled; cited: Thisse-Ward-Wendell 1984): if
`{φ ≤ 1}` is strictly convex (Definition 2.1: `𝒩* = ∅`), then `𝒫(A) = conv(A)` for every compact `A ⊆ ℝ²`.

The paper's derivation from Corollary 2.1 gives only `int(𝒫(A)) = int(conv(A))`; the closed identity
is the cited result. -/
def Cor22ThisseStmt : Prop :=
  ∀ φ : PlanarNorm, φ.IsStrictlyConvexBall →
    ∀ A : Set Plane, IsCompact A → paretoHull φ A = convexHull ℝ A

/-- **Proposition 2.2** (`prop:formula_thing`): for each
`ξ ∈ ℝ²` and `p ∈ 𝒩*`, eq. `eq:planar_thing`
`⟨ξ^⊥, v_p^*⟩ = (w_p × v_p)⁻¹ ⟨ξ, w_p⟩` and `⟨ξ^⊥, w_p^*⟩ = -(w_p × v_p)⁻¹ ⟨ξ, v_p⟩`, and eq. `eq:duality`
`⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p| = -|v_p × w_p| ⟨ξ^⊥, v_p^*⟩⟨ξ^⊥, w_p^*⟩`.
No division by zero: `w_p × v_p > 0` for `p ∈ 𝒩*` (eq. `eq:normball-facets`). -/
def Prop22Stmt : Prop :=
  ∀ (φ : PlanarNorm) (ξ : Plane), ∀ p ∈ φ.cornerSet,
    ⟪perp ξ, φ.dualFlatV p⟫_ℝ = (cross (φ.flatW p) (φ.flatV p))⁻¹ * ⟪ξ, φ.flatW p⟫_ℝ ∧
    ⟪perp ξ, φ.dualFlatW p⟫_ℝ = -(cross (φ.flatW p) (φ.flatV p))⁻¹ * ⟪ξ, φ.flatV p⟫_ℝ ∧
    ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| =
      -|cross (φ.flatV p) (φ.flatW p)| * ⟪perp ξ, φ.dualFlatV p⟫_ℝ * ⟪perp ξ, φ.dualFlatW p⟫_ℝ

/-- **Proposition 2.3** (`prop:key-duality`): if `p ∈ 𝒩*`
and `ξ ∈ ℝ²`, then `-ξ ∈ Q_p^*` iff `ξ^⊥ ∈ 𝒬_p`, and `-ξ ∈ int(Q_p^*)` iff `ξ^⊥ ∈ int(𝒬_p)`. -/
def Prop23KeyDualityStmt : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ ξ : Plane,
    (-ξ ∈ φ.flatDualCone p ↔ perp ξ ∈ φ.facetCone p) ∧
    (-ξ ∈ interior (φ.flatDualCone p) ↔ perp ξ ∈ interior (φ.facetCone p))

/-- **Proposition 2.4** (`prop:noncoercive`):
(i) given `ξ ∈ ℝ²`, there are at most two `p ∈ 𝒩*` with `⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p| > 0`, and such `p`
satisfy `ξ^⊥ ∈ int(𝒬_p) ∪ (-int(𝒬_p))`; (ii) given `ξ ∈ ℝ²`, `H̄_φ(ξ) = 0` iff `ξ^⊥ ∈ cone(ℰ)`.
Part (ii) is stated for the `EReal`-valued `H̄_φ` (`PlanarNorm.effHamiltonianE`), so the junk value `⊤.toReal = 0`
is not involved. -/
def Prop24NoncoerciveStmt : Prop :=
  ∀ φ : PlanarNorm,
    (∀ ξ : Plane,
      {p ∈ φ.cornerSet | 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)|}.encard ≤ 2 ∧
      ∀ p ∈ φ.cornerSet, 0 < ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| →
        perp ξ ∈ interior (φ.facetCone p) ∪ -interior (φ.facetCone p)) ∧
    (∀ ξ : Plane, φ.effHamiltonianE ξ = 0 ↔ perp ξ ∈ coneOf φ.extremeSet)

/-- **Lemma 2.2** (`lemma:local-boundedness`): for each
`p ∈ 𝒩*`, with `θ(p) = (π - arcsin(w_p × v_p))/2`,
`⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p| ≤ ‖ξ‖² tan(θ(p)) / 2` for each `ξ ∈ Q_p^*`.

No junk value: `0 < w_p × v_p ≤ 1` for `p ∈ 𝒩*`, so `θ(p) ∈ [π/4, π/2)` and `tan` is evaluated away from its
pole. Reported: this printed `θ(p)` exceeds the angle `θ₀(p) = (π - arccos⟨w_p, v_p⟩)/2` produced by the proof
when `⟨w_p, v_p⟩ < 0`, so the printed bound is true but weaker than the proof gives (see the module docstring). -/
def Lemma22LocalBoundednessStmt : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ ξ ∈ φ.flatDualCone p,
    ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| ≤
      ‖ξ‖ ^ 2 * Real.tan ((Real.pi - Real.arcsin (cross (φ.flatW p) (φ.flatV p))) / 2) / 2

/-- Support statement for the proof of Proposition 2.5, not a numbered result.
It is Lemma 2.2 (`lemma:local-boundedness`) with the angle
that the proof derives: for each `p ∈ 𝒩*`, with `θ₀(p) = (π - arccos⟨w_p, v_p⟩)/2`,
`⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p| ≤ ‖ξ‖² tan(θ₀(p)) / 2` for each `ξ ∈ Q_p^*`.

This is the angle produced by the proof (after a rotation, `⟨w_p, v_p⟩ = -cos 2θ₀`) and the one needed in the proof
of Proposition 2.5. Writing `α ∈ (0, π)` for the angle from `w_p` to `v_p`, the bound reads
`⟨ξ, v_p⟩⟨ξ, w_p⟩ ≤ ‖ξ‖² cos²(α/2)` for `ξ ∈ Q_p^*` (attained at the bisector of `-Q_p`). For a basis as in
eq. `eq:normball-facets`, `θ₀(p) ≤ θ(p)` with equality iff `⟨w_p, v_p⟩ ≥ 0`, so this implies the printed
`Lemma22LocalBoundednessStmt`.

No junk value: when the basis of eq. `eq:normball-facets` exists (`PlanarNorm.IsFlatConeBasis`, claimed for
`p ∈ 𝒩*`), `‖w_p‖ = ‖v_p‖ = 1` and `w_p × v_p > 0` give `|⟨w_p, v_p⟩| < 1`,
`arccos⟨w_p, v_p⟩ ∈ (0, π)` and `θ₀(p) ∈ (0, π/2)`; otherwise `w_p = v_p = 0` and `θ₀(p) = π/4`. Either way `tan`
is evaluated away from its pole. -/
def Lemma22LocalBoundednessCorrectedStmt : Prop :=
  ∀ φ : PlanarNorm, ∀ p ∈ φ.cornerSet, ∀ ξ ∈ φ.flatDualCone p,
    ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ / |cross (φ.flatV p) (φ.flatW p)| ≤
      ‖ξ‖ ^ 2 * Real.tan ((Real.pi - Real.arccos ⟪φ.flatW p, φ.flatV p⟫_ℝ) / 2) / 2

/-- **Proposition 2.5** (`prop:hj-finite-set`): for each
`R, M > 0`, the set
`𝒩*_{R,M} = {p ∈ 𝒩* | |v_p × w_p|⁻¹ ⟨ξ, v_p⟩⟨ξ, w_p⟩ ≥ M for some ξ ∈ B(0, R)}` is finite.
`B(0, R)` is the closed Euclidean ball `Metric.closedBall 0 R` (convention of `ParetoPeeling.Defs.Plane`). -/
def Prop25Stmt : Prop :=
  ∀ (φ : PlanarNorm) (R M : ℝ), 0 < R → 0 < M →
    {p ∈ φ.cornerSet | ∃ ξ ∈ Metric.closedBall (0 : Plane) R,
      M ≤ |cross (φ.flatV p) (φ.flatW p)|⁻¹ * ⟪ξ, φ.flatV p⟫_ℝ * ⟪ξ, φ.flatW p⟫_ℝ}.Finite

/-- **Proposition 2.6** (unlabeled): `H̄_φ` is continuous,
for an arbitrary norm `φ`.

Stated as: `H̄_φ(ξ) < ∞` for every `ξ` (so the real-valued `PlanarNorm.effHamiltonian`, defined through `toReal`,
never hits the junk value `⊤.toReal = 0`; the paper derives this finiteness from Proposition 2.4 (i)), and
`PlanarNorm.effHamiltonian φ` is continuous. -/
def Prop26ContinuityStmt : Prop :=
  ∀ φ : PlanarNorm, (∀ ξ : Plane, φ.effHamiltonianE ξ ≠ ⊤) ∧ Continuous φ.effHamiltonian

/-- **Lemma 2.3** (`lemma:affine-invariance`), in the
corrected form: for `A ⊆ ℝ²` finite and any bijective linear map
`L : ℝ² → ℝ²`, `x ∈ int(𝒫(A)) ⟺ L(x) ∈ int(𝒫_L(L(A)))`, where `𝒫_L` is the Pareto hull with respect to the norm
`φ ∘ L⁻¹`.

The paper prints `φ ∘ L`; that form is false (`Lemma23AffineInvariancePrintedStmt`, refuted by
`Lemma23Counterexample.not_lemma23AffineInvariancePrintedStmt`). The proof transports the cones of
`φ` by `L`; these are the cones of `φ ∘ L⁻¹`, since `(φ ∘ L⁻¹)(L(a) - L(x)) = φ(a - x)`. -/
def Lemma23AffineInvarianceStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ (L : Plane ≃ₗ[ℝ] Plane) (x : Plane),
    x ∈ interior (paretoHull φ A) ↔ L x ∈ interior (paretoHull (φ.compLinearEquiv L.symm) (L '' A))

/-- Lemma 2.3 (`lemma:affine-invariance`) **as printed**, with
`𝒫_L` the Pareto hull with respect to the norm `φ ∘ L`.

FALSE (`Lemma23Counterexample.not_lemma23AffineInvariancePrintedStmt`). Since `𝒫_{φ∘L}(L(A)) = L(𝒫_{φ∘L²}(A))`,
the printed claim amounts to `int 𝒫_φ(A) = int 𝒫_{φ∘L²}(A)`. Counterexample: `φ = ℓ¹`, `A = {(±1, ±2)}`, `x = 0`,
and `L` either the rotation by `π/8` (then `φ ∘ L² = √2 ℓ^∞`) or, as formalized, the rotation-dilation
`L(x₁, x₂) = (2x₁ - x₂, x₁ + 2x₂)`: `0 ∈ int 𝒫_{ℓ¹}(A)` but `0 ∉ 𝒫_{ℓ¹∘L}(L(A))`. -/
def Lemma23AffineInvariancePrintedStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ (L : Plane ≃ₗ[ℝ] Plane) (x : Plane),
    x ∈ interior (paretoHull φ A) ↔ L x ∈ interior (paretoHull (φ.compLinearEquiv L) (L '' A))

/-- **Corollary 2.3** (`cor:affine_invariance`), in the
corrected form: for any finite `A ⊆ ℝ²` and any bijective linear map `L`,
`h_A(x) = h_{L(A)}(L(x))`, the height function `h_{L(A)}` being taken with respect to the norm `φ ∘ L⁻¹`
(the norm of the corrected Lemma 2.3, `Lemma23AffineInvarianceStmt`). -/
def Cor23AffineStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ (L : Plane ≃ₗ[ℝ] Plane) (x : Plane),
    height φ A x = height (φ.compLinearEquiv L.symm) (L '' A) (L x)

/-- Corollary 2.3 (`cor:affine_invariance`) **as printed**, with
`h_{L(A)}` taken with respect to the norm `φ ∘ L` of the printed Lemma 2.3.

FALSE (`Lemma23Counterexample.not_cor23AffinePrintedStmt`): in the counterexample of
`Lemma23AffineInvariancePrintedStmt` the two heights at `x = 0` are `≥ 1` and `0`. -/
def Cor23AffinePrintedStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ (L : Plane ≃ₗ[ℝ] Plane) (x : Plane),
    height φ A x = height (φ.compLinearEquiv L) (L '' A) (L x)

/-! ### The printed Lemma 2.3 and Corollary 2.3 are false -/

namespace Lemma23Counterexample

/-- The `ℓ¹` norm `x ↦ |x₁| + |x₂|` on `ℝ²`. -/
noncomputable def ellOne : PlanarNorm where
  toSeminorm :=
    (normSeminorm ℝ ℝ).comp (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap +
      (normSeminorm ℝ ℝ).comp (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap
  eq_zero_of_map_eq_zero' x hx := by
    have hx' : ‖x 0‖ + ‖x 1‖ = 0 := hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx'
    have h0 : x 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
    have h1 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
    ext i
    fin_cases i <;> simp [h0, h1]

lemma ellOne_apply (x : Plane) : ellOne x = |x 0| + |x 1| := by
  simp [ellOne, Real.norm_eq_abs]

/-- The bijective linear map `L(x₁, x₂) = (2x₁ - x₂, x₁ + 2x₂)` (rotation by `arctan(1/2)` and dilation by `√5`). -/
noncomputable def rotDil : Plane ≃ₗ[ℝ] Plane where
  toFun x := pt (2 * x 0 - x 1) (x 0 + 2 * x 1)
  invFun x := pt ((2 * x 0 + x 1) / 5) ((2 * x 1 - x 0) / 5)
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv x := by ext i; fin_cases i <;> simp <;> ring

lemma rotDil_apply (x : Plane) : rotDil x = pt (2 * x 0 - x 1) (x 0 + 2 * x 1) := rfl

/-- The four points `A = {(±1, ±2)}`. -/
noncomputable def A : Set Plane := {pt 1 2, pt (-1) 2, pt 1 (-2), pt (-1) (-2)}

lemma A_finite : A.Finite := by simp [A]

/-- The unit ball lies in `𝒫_{ℓ¹}(A)`: `x` lies on an `ℓ¹`-geodesic between `(1, 2)` and `(-1, -2)` and between
`(1, -2)` and `(-1, 2)`, so a point `y` that is not farther from any point of `A` equals `x`. -/
lemma ball_subset_paretoHull : Metric.ball (0 : Plane) 1 ⊆ paretoHull ellOne A := by
  intro x hx y hyx
  rw [mem_ball_zero_iff] at hx
  have hx0 : |x 0| < 1 := by
    have := PiLp.norm_apply_le x 0; rw [Real.norm_eq_abs] at this; linarith
  have hx1 : |x 1| < 1 := by
    have := PiLp.norm_apply_le x 1; rw [Real.norm_eq_abs] at this; linarith
  rw [abs_lt] at hx0 hx1
  by_contra hcon
  push Not at hcon
  have h1 := hcon (pt 1 2) (by simp [A])
  have h2 := hcon (pt (-1) 2) (by simp [A])
  have h3 := hcon (pt 1 (-2)) (by simp [A])
  have h4 := hcon (pt (-1) (-2)) (by simp [A])
  simp only [ellOne_apply, PiLp.sub_apply, pt_zero, pt_one] at h1 h2 h3 h4
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - x 0), abs_of_pos (by linarith : (0 : ℝ) < 2 - x 1)] at h1
  rw [abs_of_neg (by linarith : -1 - x 0 < 0), abs_of_pos (by linarith : (0 : ℝ) < 2 - x 1)] at h2
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - x 0), abs_of_neg (by linarith : -2 - x 1 < 0)] at h3
  rw [abs_of_neg (by linarith : -1 - x 0 < 0), abs_of_neg (by linarith : -2 - x 1 < 0)] at h4
  have := le_abs_self (1 - y 0); have := neg_le_abs (1 - y 0)
  have := le_abs_self (-1 - y 0); have := neg_le_abs (-1 - y 0)
  have := le_abs_self (2 - y 1); have := neg_le_abs (2 - y 1)
  have := le_abs_self (-2 - y 1); have := neg_le_abs (-2 - y 1)
  apply hyx
  ext i
  fin_cases i
  · show y 0 = x 0
    linarith
  · show y 1 = x 1
    linarith

lemma zero_mem_interior_paretoHull : (0 : Plane) ∈ interior (paretoHull ellOne A) :=
  mem_interior.mpr ⟨_, ball_subset_paretoHull, Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩

/-- `0 ∉ 𝒫_{ℓ¹∘L}(L(A))`: the point `y = (3/5, 1/5)` (with `L(y) = (1, 1)`) is at the same `ℓ¹∘L` distance as `0`
from each of the four points of `L(A)`. -/
lemma zero_not_mem_paretoHull_comp :
    (0 : Plane) ∉ paretoHull (ellOne.compLinearEquiv rotDil) (rotDil '' A) := by
  intro h
  obtain ⟨b, hb, hlt⟩ := h (pt (3 / 5) (1 / 5)) (by
    intro h0
    have := congrArg (fun z : Plane => z 0) h0
    norm_num at this)
  obtain ⟨a, ha, rfl⟩ := hb
  simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    · simp only [PlanarNorm.compLinearEquiv_apply, ellOne_apply, rotDil_apply, PiLp.sub_apply, pt_zero,
        pt_one, sub_zero] at hlt
      norm_num [abs_of_pos, abs_of_neg] at hlt

/-- The printed Lemma 2.3 is false. -/
theorem not_lemma23AffineInvariancePrintedStmt : ¬ Lemma23AffineInvariancePrintedStmt := by
  intro h
  have h1 := (h ellOne A A_finite rotDil 0).mp zero_mem_interior_paretoHull
  rw [map_zero] at h1
  exact zero_not_mem_paretoHull_comp (interior_subset h1)

/-- The printed Corollary 2.3 is false. -/
theorem not_cor23AffinePrintedStmt : ¬ Cor23AffinePrintedStmt := by
  intro h
  have h1 := h ellOne A A_finite rotDil 0
  rw [map_zero] at h1
  have hL : height (ellOne.compLinearEquiv rotDil) (rotDil '' A) 0 = 0 := by
    rw [height, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro k ⟨hk, hmem⟩
    have hsub : peel (ellOne.compLinearEquiv rotDil) (rotDil '' A) k ⊆
        peel (ellOne.compLinearEquiv rotDil) (rotDil '' A) 1 := peel_antitone _ _ hk
    rw [peel_one] at hsub
    exact zero_not_mem_paretoHull_comp (hsub (interior_subset hmem))
  have hA : height ellOne A 0 ≠ 0 := by
    rw [height, Ne, Set.encard_eq_zero, ← Ne, ← Set.nonempty_iff_ne_empty]
    exact ⟨1, le_rfl, by rw [peel_one]; exact zero_mem_interior_paretoHull⟩
  exact hA (h1.trans hL)

end Lemma23Counterexample

end ParetoPeeling
