import ParetoPeeling.Statements.Section1
import ParetoPeeling.Statements.Section2
import ParetoPeeling.Statements.Section4
import ParetoPeeling.Statements.Section7
import ParetoPeeling.Infra.HalfRelaxed
import ParetoPeeling.Infra.ParetoHull
import ParetoPeeling.Steps.Sec1.Thm11
import ParetoPeeling.Steps.Sec4.Lemma42

/-! # Proposition 4.3 and Theorem 1.1 are false: the steps of the counterexample

Proposition 4.3 (`prop:subsolution`, proof in Section 5) claims that a.s.
the upper half-relaxed limit `u^*` of `ū_n = n^{-1/2} u_{X_{nf}}` is a viscosity subsolution of `H̄_φ(Du) = f` in `U`.
The admissible data `(φ, U, f)` below are such that a.s. `u^*` is *not* a viscosity
subsolution; the same data satisfy every hypothesis of Theorem 1.1 (`theorem:pareto-convergence`), whose
limit would be such a subsolution. This file splits the counterexample into steps and proves the reductions
`not_prop43_of_steps` and `not_thm11_of_steps`.

**The data** (with the densities normalized as explained under "Walls" below).
* `φ = ℓ¹` (`Lemma23Counterexample.ellOne`): `𝒩* = {(±1, ±1)}`, the flat cones are the four closed quadrants and
  `H̄_φ(ξ) = |ξ₁ ξ₂|`; only `H̄_φ(ξ) ≥ ξ₁ ξ₂` is used (`Prop43RefHamiltonianStep`, from the corner `p = (-1, 1)`, whose
  flat cone is `[0, ∞)²`).
* `U = (-20, 20)²` (`domain`), `B = B̄(0, 1/10)` (`ball0`).
* `f = density λ = max(λ η₀, λ b_R, b_W)` with `η₀ = 10⁻¹⁰` (`bgRatio`), `b_R` the bump (trapezoid of margin
  `ε = 10⁻⁴`, `margin`) of the two *chain rectangles* `R₁ = [-1, 1] × [2, 3]`, `R₂ = [2, 3] × [-1, 1]`, and `b_W` the
  bump of the four *walls*, the squares of half side `1/2` centred at `(11, 11)`, `(-11, -11)`, `(6, 1)`, `(1, 6)`
  (at rational centres). So `f = λ` on `R₁ ∪ R₂`, `f = 1` on the walls, `f = λ η₀` off the
  `ε`-neighbourhoods (in particular on `B`), and `λ η₀ ≤ f ≤ 1`.

**Walls.** Wall heights `≥ c₀ √(Mbig n)` for walls of density `Mbig` also follow from an iterated corner-square
argument with Hoeffding's inequality. Here they come from the proved box-growth Lemma 7.4 (`lemma74`) at the corner
`p = (-1, 1)`: `u_n(x₀) ≥ ρ(1) · (1/2) · √n` eventually at each wall centre (`Prop43RefWallStep`). The chain density `λ`
is then chosen small against `ρ(1)` (`2 √(2 λ) < ρ(1)/4`), which amounts to a large wall density `Mbig` after division of all
densities by `Mbig`; heights scale by `√λ`, `H̄_φ` and `f` by `λ`, so all margins are unchanged.

**The steps.**
* (F1) `Prop43RefQuadrantHullStep`: for `B` finite, `x ∈ int 𝒫(B)` iff `B` meets the four open quadrants at `x`
  (Theorem 2.1 for `ℓ¹`, elementary). Consequences (deterministic, in the reduction of `Prop43RefBoundsStep`): the
  lower bound along anti-diagonal chains below walls, and (F2) `u_A(x) ≤ ℓ_UL(A ∩ UL(x))`, `u_A(x) ≤ ℓ_LR(A ∩ LR(x))`.
* (P1), (P2) `Prop43RefAntidiagChainStep`: Proposition 3.1 for strict anti-diagonal chains in coordinate boxes (the
  reflection `(z₁, z₂) ↦ (z₁, -z₂)` of `X_{nf}`, plus the a.s. absence of ties), from `LongestChainBoxInput`.
* (P3) `Prop43RefWallStep`: the wall heights, from Lemma 7.4.
* Geometry: `Prop43RefDensityValuesStep` (the values of `f` on the boxes of the geometry of the bounds).
* Bounds: `Prop43RefBoundsStep`: a.s., on `B`, `√λ g ≤ u^* ≤ √λ (g + 1/200)` with
  `g(x) = 2 min(√(1 + x₁), √(1 + x₂))` (`lowerProfile`), with the margin `1/200` (small `ε`, `η₀`).
* Touching: `Prop43RefTouchingStep`: no `w` with these bounds is a subsolution of `H(Dw) ≤ f` with `H(ξ) ≥ ξ₁ ξ₂` and
  `f < λ/10` on `B`: `ψ(x) = √λ (2 + (x₁ + x₂)/2 + |x|²)` plus the constant `max_B (w - ψ)` touches `w` from above at an
  interior maximum point `x₁` (`|x₁|² ≤ 1/200`), where `H(Dψ(x₁)) ≥ λ (1/2 - 2 √(1/200))² > λ/10 > f(x₁)`.
* Model: `Thm11PoissonRealizationStep` (a Poisson sequence of intensity `nf` in `U` exists; proved).
-/

open MeasureTheory Filter Set Topology
open scoped Pointwise

namespace ParetoPeeling

namespace Prop43Refutation

universe u

open Lemma23Counterexample (ellOne)

/-! ## The data -/

/-- The margin `ε = 10⁻⁴` of the bumps of the density. -/
noncomputable def margin : ℝ := 1 / 10000

/-- The background ratio `η₀ = 10⁻¹⁰`: the density is `λ η₀` away from the chain rectangles and the walls. -/
noncomputable def bgRatio : ℝ := 1 / 10 ^ 10

/-- The domain `U = (-20, 20)²`. -/
def domain : Set Plane := {z | |z 0| < 20 ∧ |z 1| < 20}

/-- The closed ball `B = B̄(0, 1/10)` on which `u^*` fails to be a subsolution. -/
def ball0 : Set Plane := Metric.closedBall 0 (1 / 10)

/-- The trapezoid of `[a, b]` with margin `ε`: `1` on `[a, b]`, `0` off `(a - ε, b + ε)`, affine in between. -/
noncomputable def trap (a b t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a) / margin + 1) ((b - t) / margin + 1)))

/-- The bump of the box `[a, b] × [c, d]`: `1` on the box, `0` off its open `ε`-neighbourhood (for the sup norm). -/
noncomputable def boxBump (a b c d : ℝ) (z : Plane) : ℝ :=
  min (trap a b (z 0)) (trap c d (z 1))

/-- The bump of the chain rectangles `R₁ = [-1, 1] × [2, 3]` and `R₂ = [2, 3] × [-1, 1]`. -/
noncomputable def chainBump (z : Plane) : ℝ :=
  max (boxBump (-1) 1 2 3 z) (boxBump 2 3 (-1) 1 z)

/-- The bump of the four walls, the squares of half side `1/2` centred at `(11, 11)`, `(-11, -11)`, `(6, 1)`,
`(1, 6)`. -/
noncomputable def wallBump (z : Plane) : ℝ :=
  max (max (boxBump (21 / 2) (23 / 2) (21 / 2) (23 / 2) z) (boxBump (-23 / 2) (-21 / 2) (-23 / 2) (-21 / 2) z))
    (max (boxBump (11 / 2) (13 / 2) (1 / 2) (3 / 2) z) (boxBump (1 / 2) (3 / 2) (11 / 2) (13 / 2) z))

/-- The centres of the four walls. -/
noncomputable def wallCentres : Set Plane :=
  {pt 11 11, pt (-11) (-11), pt 6 1, pt 1 6}

/-- The density `f = max(λ η₀, λ b_R, b_W)` of the counterexample. -/
noncomputable def density (lam : ℝ) (z : Plane) : ℝ :=
  max (lam * bgRatio) (max (lam * chainBump z) (wallBump z))

/-- The profile `g(x) = 2 min(√(1 + x₁), √(1 + x₂))`: `√λ g` is the limit shape of `ū_n` on `B`. -/
noncomputable def lowerProfile (x : Plane) : ℝ :=
  2 * min (Real.sqrt (1 + x 0)) (Real.sqrt (1 + x 1))

/-- The open upper-left quadrant `UL(x) = {z₁ < x₁, z₂ > x₂}`. -/
def openUL (x : Plane) : Set Plane := {z | z 0 < x 0 ∧ x 1 < z 1}

/-- The open upper-right quadrant `UR(x) = {z₁ > x₁, z₂ > x₂}`. -/
def openUR (x : Plane) : Set Plane := {z | x 0 < z 0 ∧ x 1 < z 1}

/-- The open lower-left quadrant `LL(x) = {z₁ < x₁, z₂ < x₂}`. -/
def openLL (x : Plane) : Set Plane := {z | z 0 < x 0 ∧ z 1 < x 1}

/-- The open lower-right quadrant `LR(x) = {z₁ > x₁, z₂ < x₂}`. -/
def openLR (x : Plane) : Set Plane := {z | x 0 < z 0 ∧ z 1 < x 1}

/-- A strict anti-diagonal chain: two distinct points are strictly ordered by `z₁ ↑, z₂ ↓` (each lies in the open
upper-left quadrant of the other or conversely). These are the chains counted by `ℓ_UL = ℓ_LR`; after the reflection
`(z₁, z₂) ↦ (z₁, -z₂)` they are the chains of the component-wise order of eq. `eq:component-wise-order`. -/
def IsAntidiagChain (C : Set Plane) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a 0 < b 0 ∧ b 1 < a 1) ∨ (b 0 < a 0 ∧ a 1 < b 1)

/-- The six background boxes of the upper bound (geometry): for `|y₁|, |y₂| ≤ 1/5`, `UL(y) ∩ U` is covered by
the first three and the thickened `R₁` cut at `y₁`, `LR(y) ∩ U` by the last three and the thickened `R₂` cut at `y₂`;
`f = λ η₀` on all six. -/
noncomputable def backgroundBoxes : Set Plane :=
  rect (pt (-20) (-1 / 5)) (pt (-1 - margin) 20) ∪ rect (pt (-1 - margin) (-1 / 5)) (pt (1 / 5) (2 - margin)) ∪
    rect (pt (-1 - margin) (3 + margin)) (pt (1 / 5) 20) ∪ rect (pt (-1 / 5) (-20)) (pt 20 (-1 - margin)) ∪
    rect (pt (-1 / 5) (-1 - margin)) (pt (2 - margin) (1 / 5)) ∪ rect (pt (3 + margin) (-1 - margin)) (pt 20 (1 / 5))

/-! ## Elementary facts on the domain -/

lemma abs_coord_le (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma isOpen_domain : IsOpen domain := by
  have h0 : Continuous fun z : Plane => z 0 := by fun_prop
  have h1 : Continuous fun z : Plane => z 1 := by fun_prop
  exact (isOpen_lt (continuous_abs.comp h0) continuous_const).inter
    (isOpen_lt (continuous_abs.comp h1) continuous_const)

lemma isBounded_domain : Bornology.IsBounded domain := by
  refine isBounded_iff_forall_norm_le.2 ⟨40, fun z hz => ?_⟩
  obtain ⟨h0, h1⟩ := hz
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  calc Real.sqrt (z 0 ^ 2 + z 1 ^ 2) ≤ Real.sqrt (40 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [abs_lt.1 h0, abs_lt.1 h1])
    _ = 40 := Real.sqrt_sq (by norm_num)

lemma ball0_subset_domain : ball0 ⊆ domain := fun z hz => by
  have hz' : ‖z‖ ≤ 1 / 10 := by simpa [ball0] using hz
  exact ⟨by linarith [abs_coord_le z 0], by linarith [abs_coord_le z 1]⟩

/-! ## The steps -/

/-- **Step (Hamiltonian)**: `H̄_φ(ξ) ≥ ξ₁ ξ₂` for `φ = ℓ¹` (eq. `eq:effective-hamiltonian`): the corner
`p = (-1, 1) ∈ 𝒩*` has `(w_p, v_p) = (e₁, e₂)`, so its term is `⟨ξ, v_p⟩⟨ξ, w_p⟩ / |v_p × w_p| = ξ₁ ξ₂`, and `H̄_φ` is
finite (Proposition 2.6, `prop26`). -/
def Prop43RefHamiltonianStep : Prop :=
  ∀ ξ : Plane, ξ 0 * ξ 1 ≤ ellOne.effHamiltonian ξ

/-- **Step (admissibility of the density)**: for `0 < λ ≤ 1`, `f = density λ` is bounded, strictly positive and
continuous in `U` (`IsAdmissibleDensity`), and `f < λ/10` on `B` (there `f = λ η₀`). -/
def Prop43RefDensityStep : Prop :=
  ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    IsAdmissibleDensity domain (density lam) ∧ ∀ x ∈ ball0, density lam x < lam / 10

/-- **Step (the values of the density)** (geometry): for `0 < λ ≤ 1`, `f = λ` on `R₁ ∪ R₂`, `f ≤ λ` on the
thickened rectangles cut at `1/5`, `f = λ η₀` on the six background boxes and on `B`, and `f = 1` on each wall (the
square of half side `1/2` around a wall centre). -/
def Prop43RefDensityValuesStep : Prop :=
  ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
    (∀ z ∈ rect (pt (-1) 2) (pt 1 3) ∪ rect (pt 2 (-1)) (pt 3 1), density lam z = lam) ∧
    (∀ z ∈ rect (pt (-1 - margin) (2 - margin)) (pt (1 / 5) (3 + margin)) ∪
        rect (pt (2 - margin) (-1 - margin)) (pt (3 + margin) (1 / 5)), density lam z ≤ lam) ∧
    (∀ z ∈ backgroundBoxes ∪ ball0, density lam z = lam * bgRatio) ∧
    (∀ x₀ ∈ wallCentres, ∀ z ∈ x₀ +ᵥ rect (pt (-(1 / 2)) (-(1 / 2))) (pt (1 / 2) (1 / 2)), density lam z = 1)

/-- **Step (F1)** (Theorem 2.1 for `φ = ℓ¹`): for `B` finite, `x ∈ int 𝒫(B)` iff `B` meets the four open
quadrants at `x`. -/
def Prop43RefQuadrantHullStep : Prop :=
  ∀ B : Set Plane, B.Finite → ∀ x : Plane,
    x ∈ interior (paretoHull ellOne B) ↔
      ((B ∩ openUL x).Nonempty ∧ (B ∩ openUR x).Nonempty ∧ (B ∩ openLL x).Nonempty ∧ (B ∩ openLR x).Nonempty)

/-- **Step (P1), (P2)** (Proposition 3.1 for strict anti-diagonal chains): a.s., for every closed box
`R = [a, b] × [c, d]` and `θ > 0`: if `f ≤ λ` on `R ∩ U`, then eventually every strict anti-diagonal chain in
`X_{nf} ∩ R` has at most `(2 √(λ |R|) + θ) √n` points; if `R ⊆ U` and `f ≥ λ` on `R`, then eventually there is one
with at least `(2 √(λ |R|) - θ) √n` points. -/
def Prop43RefAntidiagChainStep : Prop :=
  ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ a b c d : ℝ, a < b → c < d → ∀ lam : ℝ, 0 ≤ lam → ∀ θ : ℝ, 0 < θ →
        ((∀ z ∈ rect (pt a c) (pt b d), z ∈ U → f z ≤ lam) →
          ∀ᶠ n : ℕ in atTop, ∀ C ⊆ X n ω ∩ rect (pt a c) (pt b d), IsAntidiagChain C →
            (C.ncard : ℝ) ≤ (2 * Real.sqrt (lam * ((b - a) * (d - c))) + θ) * Real.sqrt n) ∧
        ((∀ z ∈ rect (pt a c) (pt b d), z ∈ U ∧ lam ≤ f z) →
          ∀ᶠ n : ℕ in atTop, ∃ C ⊆ X n ω ∩ rect (pt a c) (pt b d), IsAntidiagChain C ∧ C.Finite ∧
            (2 * Real.sqrt (lam * ((b - a) * (d - c))) - θ) * Real.sqrt n ≤ C.ncard)

/-- **Step (P3)** (the walls, from Lemma 7.4 `lemma74` at the corner `p = (-1, 1)` of `ℓ¹`, whose flat cone is
`[0, ∞)²`): there is `c > 0` such that, for every admissible `(U, f)` and Poisson sequence, a.s., at every rational
`x₀` with `f(x₀) = 1` whose closed square of half side `1/2` lies in `{f > 1/2} ∩ U`, eventually `u_n(x₀) ≥ c √n`
(`c = ρ(1)/2`, with all four `u_n(y^{±,±}) ≥ 0`). -/
def Prop43RefWallStep : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, f x₀ = 1 →
          x₀ +ᵥ rect (pt (-(1 / 2)) (-(1 / 2))) (pt (1 / 2) (1 / 2)) ⊆ {x | x ∈ U ∧ 1 / 2 < f x} →
          ∀ᶠ n : ℕ in atTop, c * Real.sqrt n ≤ heightReal ellOne (X n ω) x₀

/-- **Step (the bounds on `B`)** (lower and upper bound): for some `0 < λ ≤ 1` (small against the wall
constant of `Prop43RefWallStep`) and every Poisson sequence `X_{nf}` of intensity `n f` in `U`, `f = density λ`, a.s.,
for all `x ∈ B`, `√λ g(x) ≤ u^*(x) ≤ √λ (g(x) + 1/200)`. -/
def Prop43RefBoundsStep : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity domain fun x => (n : ℝ) * density lam x)) →
      ∀ᵐ ω ∂P, ∀ x ∈ ball0,
        ((Real.sqrt lam * lowerProfile x : ℝ) : EReal) ≤
            upperHalfRelaxedLimit (fun n => rescaledHeight ellOne n (X n ω)) x ∧
          upperHalfRelaxedLimit (fun n => rescaledHeight ellOne n (X n ω)) x ≤
            ((Real.sqrt lam * (lowerProfile x + 1 / 200) : ℝ) : EReal)

/-- **Step (the touching argument)**: let `κ > 0`, `H(ξ) ≥ ξ₁ ξ₂`, `B ⊆ U`, `f < κ²/10` on `B` and
`κ g ≤ w ≤ κ (g + 1/200)` on `B`. Then `w` is not a viscosity subsolution of `H(Dw) ≤ f` in `U` (Definition 4.1(i)):
the test function `ψ(x) = κ (2 + (x₁ + x₂)/2 + |x|²) + max_B (w - ψ)` touches `w` from above at a maximum point `x₁` of
`w - ψ` on `B`, which satisfies `|x₁|² ≤ 1/200` (as `g(x) ≤ 2 + (x₁ + x₂)/2` and `(w - ψ)(0) ≥ 0`), and
`H(Dψ(x₁)) ≥ κ² (1/2 - 2 √(1/200))² > κ²/10 > f(x₁)`. -/
def Prop43RefTouchingStep : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ (H f : Plane → ℝ) (U : Set Plane) (w : Plane → EReal),
    ball0 ⊆ U → (∀ x ∈ ball0, f x < κ ^ 2 / 10) → (∀ ξ : Plane, ξ 0 * ξ 1 ≤ H ξ) →
    (∀ x ∈ ball0, ((κ * lowerProfile x : ℝ) : EReal) ≤ w x ∧ w x ≤ ((κ * (lowerProfile x + 1 / 200) : ℝ) : EReal)) →
    ¬ IsViscositySubsolutionEReal H f U w

/-- **Step (the hypotheses of Theorem 1.1)**: `ℓ¹` has a boundary facet (eq. `eq:linear-assumption`), and
`U = (-20, 20)²` is Pareto efficient (convex, Lemma 4.1) and compatible with `ℓ¹` (at `x₀ ∈ ∂U` the closed quadrant
`[0, ∞)²` or `(-∞, 0]²`, a flat cone, supports `U`). -/
def Prop43RefEfficiencyStep : Prop :=
  ellOne.HasBoundaryFacet ∧ IsParetoEfficient ellOne domain ∧ IsCompatible ellOne domain

/-! ## The reductions -/

/-- **Proposition 4.3 is false**, from the steps: for `f = density λ` and the Poisson sequence of
`Thm11PoissonRealizationStep`, a.s. `u^*` is a subsolution (Proposition 4.3) and satisfies the bounds of
`Prop43RefBoundsStep`; the touching step at `κ = √λ` contradicts this on the nonempty a.s. event. -/
theorem not_prop43_of_steps (hH : Prop43RefHamiltonianStep) (hD : Prop43RefDensityStep)
    (hT : Prop43RefTouchingStep) (hB : Prop43RefBoundsStep.{u}) (hR : Thm11PoissonRealizationStep.{u}) :
    ¬ Prop43SubsolutionStmt.{u} := by
  intro h43
  obtain ⟨lam, hlam, hlam1, hbd⟩ := hB
  obtain ⟨hadm, hsmall⟩ := hD lam hlam hlam1
  obtain ⟨Ω, _, P, _, X, hX⟩ := hR domain (density lam) isOpen_domain isBounded_domain hadm
  have h1 := h43 ellOne domain (density lam) isOpen_domain isBounded_domain hadm Ω P X hX
  have h2 := hbd Ω P X hX
  haveI : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hsub, hω⟩ := (h1.and h2).exists
  exact hT (Real.sqrt lam) (Real.sqrt_pos.2 hlam) ellOne.effHamiltonian (density lam) domain
    (upperHalfRelaxedLimit fun n => rescaledHeight ellOne n (X n ω)) ball0_subset_domain
    (fun x hx => by rw [Real.sq_sqrt hlam.le]; exact hsmall x hx) hH hω hsub

/-- **Theorem 1.1 is false**, from the steps: the data satisfy all hypotheses of Theorem 1.1
(`Prop43RefEfficiencyStep`, `Prop43RefDensityStep`); if `ū_n → ū` uniformly on `Ū` a.s., then `u^* = ū` on `B`
(`upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn`, `ū ∈ C(Ū)`), so `ū` satisfies the bounds of `Prop43RefBoundsStep`
on `B` and is a viscosity subsolution in `U`, against the touching step. -/
theorem not_thm11_of_steps (hH : Prop43RefHamiltonianStep) (hD : Prop43RefDensityStep)
    (hT : Prop43RefTouchingStep) (hB : Prop43RefBoundsStep.{u}) (hR : Thm11PoissonRealizationStep.{u})
    (hE : Prop43RefEfficiencyStep) : ¬ Thm11ParetoConvergenceStmt.{u} := by
  intro h11
  obtain ⟨lam, hlam, hlam1, hbd⟩ := hB
  obtain ⟨hadm, hsmall⟩ := hD lam hlam hlam1
  obtain ⟨hfac, heff, hcomp⟩ := hE
  obtain ⟨ub, hsol, -, hconv⟩ :=
    h11 ellOne domain (density lam) hfac isOpen_domain isBounded_domain heff hcomp hadm
  obtain ⟨Ω, _, P, _, X, hX⟩ := hR domain (density lam) isOpen_domain isBounded_domain hadm
  haveI : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω1, hω2⟩ := ((hconv Ω P X hX).and (hbd Ω P X hX)).exists
  have hnhds : ∀ x ∈ ball0, closure domain ∈ 𝓝 x := fun x hx =>
    mem_of_superset (isOpen_domain.mem_nhds (ball0_subset_domain hx)) subset_closure
  have heq : ∀ x ∈ ball0,
      upperHalfRelaxedLimit (fun n => rescaledHeight ellOne n (X n ω)) x = (ub x : EReal) := fun x hx =>
    upperHalfRelaxedLimit_eq_of_tendstoUniformlyOn (hnhds x hx) hω1 (hsol.1.continuousAt (hnhds x hx))
  have hsub : IsViscositySubsolutionEReal ellOne.effHamiltonian (density lam) domain (fun x => (ub x : EReal)) :=
    isViscositySubsolutionEReal_coe_iff.2 hsol.2.1.2.1
  refine hT (Real.sqrt lam) (Real.sqrt_pos.2 hlam) ellOne.effHamiltonian (density lam) domain
    (fun x => (ub x : EReal)) ball0_subset_domain
    (fun x hx => by rw [Real.sq_sqrt hlam.le]; exact hsmall x hx) hH (fun x hx => ?_) hsub
  have := hω2 x hx
  rw [heq x hx] at this
  exact this

/-! ## The reduction of the bounds: heights for `ℓ¹` from (F1)

(F1), (F2) and the lower bound as deterministic consequences of `Prop43RefQuadrantHullStep`: the step up
(`succ_le_height`: `u_A(x) ≥ k + 1` if the four open quadrants at `x` contain points of `A` of height `≥ k`), the step
down (`exists_le_height_of_succ_le`), chain climbing below walls (`climb_UL`, `climb_LR`) and the chains of (F2)
(`exists_chain_UL`, `exists_chain_LR`: `u_A(x) ≤ ℓ_UL(A ∩ UL(x))`, `u_A(x) ≤ ℓ_LR(A ∩ LR(x))`). -/

lemma mem_interior_peel_of_le_height' {A : Set Plane} {y : Plane} {k : ℕ}
    (hy : (k : ℕ∞) ≤ height ellOne A y) : y ∈ interior (peel ellOne A k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [peel]
  · exact (mem_interior_peel_iff_le_height A y hk).2 hy

lemma le_height_of_mem_interior_peel {A : Set Plane} {y : Plane} {k : ℕ}
    (hy : y ∈ interior (peel ellOne A k)) : (k : ℕ∞) ≤ height ellOne A y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (mem_interior_peel_iff_le_height A y hk).1 hy

lemma openUL_trans {x y z : Plane} (hy : y ∈ openUL x) (hz : z ∈ openUL y) : z ∈ openUL x :=
  ⟨hz.1.trans hy.1, hy.2.trans hz.2⟩

lemma openUR_trans {x y z : Plane} (hy : y ∈ openUR x) (hz : z ∈ openUR y) : z ∈ openUR x :=
  ⟨hy.1.trans hz.1, hy.2.trans hz.2⟩

lemma openLL_trans {x y z : Plane} (hy : y ∈ openLL x) (hz : z ∈ openLL y) : z ∈ openLL x :=
  ⟨hz.1.trans hy.1, hz.2.trans hy.2⟩

lemma openLR_trans {x y z : Plane} (hy : y ∈ openLR x) (hz : z ∈ openLR y) : z ∈ openLR x :=
  ⟨hy.1.trans hz.1, hz.2.trans hy.2⟩

/-- (F1), the step up: points of height `≥ k` in the four open quadrants at `x` give `u_A(x) ≥ k + 1`. -/
lemma succ_le_height (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) {x : Plane} {k : ℕ}
    (hUL : ∃ a ∈ A ∩ openUL x, (k : ℕ∞) ≤ height ellOne A a)
    (hUR : ∃ a ∈ A ∩ openUR x, (k : ℕ∞) ≤ height ellOne A a)
    (hLL : ∃ a ∈ A ∩ openLL x, (k : ℕ∞) ≤ height ellOne A a)
    (hLR : ∃ a ∈ A ∩ openLR x, (k : ℕ∞) ≤ height ellOne A a) :
    ((k + 1 : ℕ) : ℕ∞) ≤ height ellOne A x := by
  have hBf : (A ∩ interior (peel ellOne A k)).Finite := hA.subset inter_subset_left
  have conv : ∀ q : Set Plane, (∃ a ∈ A ∩ q, (k : ℕ∞) ≤ height ellOne A a) →
      (A ∩ interior (peel ellOne A k) ∩ q).Nonempty := by
    rintro q ⟨a, ⟨haA, haq⟩, hk⟩
    exact ⟨a, ⟨haA, mem_interior_peel_of_le_height' hk⟩, haq⟩
  have hx : x ∈ interior (peel ellOne A (k + 1)) :=
    (hQ _ hBf x).2 ⟨conv _ hUL, conv _ hUR, conv _ hLL, conv _ hLR⟩
  exact le_height_of_mem_interior_peel hx

/-- (F1), the step down: `u_A(y) ≥ k + 1` gives points of height `≥ k` in the four open quadrants at `y`. -/
lemma exists_le_height_of_succ_le (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite)
    {y : Plane} {k : ℕ} (hy : ((k + 1 : ℕ) : ℕ∞) ≤ height ellOne A y) :
    (∃ a ∈ A ∩ openUL y, (k : ℕ∞) ≤ height ellOne A a) ∧ (∃ a ∈ A ∩ openUR y, (k : ℕ∞) ≤ height ellOne A a) ∧
      (∃ a ∈ A ∩ openLL y, (k : ℕ∞) ≤ height ellOne A a) ∧
        (∃ a ∈ A ∩ openLR y, (k : ℕ∞) ≤ height ellOne A a) := by
  have hBf : (A ∩ interior (peel ellOne A k)).Finite := hA.subset inter_subset_left
  have hy' : y ∈ interior (peel ellOne A (k + 1)) := mem_interior_peel_of_le_height' hy
  obtain ⟨h1, h2, h3, h4⟩ := (hQ _ hBf y).1 hy'
  have back : ∀ q : Set Plane, (A ∩ interior (peel ellOne A k) ∩ q).Nonempty →
      ∃ a ∈ A ∩ q, (k : ℕ∞) ≤ height ellOne A a := by
    rintro q ⟨a, ⟨haA, hak⟩, haq⟩
    exact ⟨a, ⟨haA, haq⟩, le_height_of_mem_interior_peel hak⟩
  exact ⟨back _ h1, back _ h2, back _ h3, back _ h4⟩

lemma exists_UR_of_wall (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) {x w : Plane} {k : ℕ}
    (hw : w ∈ openUR x) (hwh : ((k + 1 : ℕ) : ℕ∞) ≤ height ellOne A w) :
    ∃ a ∈ A ∩ openUR x, (k : ℕ∞) ≤ height ellOne A a := by
  obtain ⟨-, ⟨a, ⟨haA, haq⟩, ha⟩, -, -⟩ := exists_le_height_of_succ_le hQ hA hwh
  exact ⟨a, ⟨haA, openUR_trans hw haq⟩, ha⟩

lemma exists_LL_of_wall (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) {x w : Plane} {k : ℕ}
    (hw : w ∈ openLL x) (hwh : ((k + 1 : ℕ) : ℕ∞) ≤ height ellOne A w) :
    ∃ a ∈ A ∩ openLL x, (k : ℕ∞) ≤ height ellOne A a := by
  obtain ⟨-, -, ⟨a, ⟨haA, haq⟩, ha⟩, -⟩ := exists_le_height_of_succ_le hQ hA hwh
  exact ⟨a, ⟨haA, openLL_trans hw haq⟩, ha⟩

lemma exists_LR_of_wall (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) {x w : Plane} {k : ℕ}
    (hw : w ∈ openLR x) (hwh : ((k + 1 : ℕ) : ℕ∞) ≤ height ellOne A w) :
    ∃ a ∈ A ∩ openLR x, (k : ℕ∞) ≤ height ellOne A a := by
  obtain ⟨-, -, -, ⟨a, ⟨haA, haq⟩, ha⟩⟩ := exists_le_height_of_succ_le hQ hA hwh
  exact ⟨a, ⟨haA, openLR_trans hw haq⟩, ha⟩

lemma exists_UL_of_wall (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) {x w : Plane} {k : ℕ}
    (hw : w ∈ openUL x) (hwh : ((k + 1 : ℕ) : ℕ∞) ≤ height ellOne A w) :
    ∃ a ∈ A ∩ openUL x, (k : ℕ∞) ≤ height ellOne A a := by
  obtain ⟨⟨a, ⟨haA, haq⟩, ha⟩, -, -, -⟩ := exists_le_height_of_succ_le hQ hA hwh
  exact ⟨a, ⟨haA, openUL_trans hw haq⟩, ha⟩

/-- Chain climbing below walls (lower bound, chains in `R₁`): if every point of `S` has points of height `≥ M`
in its open quadrants `UR`, `LL`, `LR`, then a strict anti-diagonal chain `C ⊆ A ∩ S` of `n + 1 ≤ M` points has a
point `c` (the one with the largest first coordinate) with all other points in `UL(c)` and `u_A(c) ≥ n`. -/
lemma climb_UL (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) {M : ℕ} {S : Set Plane}
    (hS : ∀ c ∈ S, (∃ y ∈ openUR c, (M : ℕ∞) ≤ height ellOne A y) ∧
      (∃ y ∈ openLL c, (M : ℕ∞) ≤ height ellOne A y) ∧ (∃ y ∈ openLR c, (M : ℕ∞) ≤ height ellOne A y)) :
    ∀ n : ℕ, ∀ C ⊆ A ∩ S, IsAntidiagChain C → C.ncard = n + 1 → n + 1 ≤ M →
      ∃ c ∈ C, (∀ c' ∈ C, c' ≠ c → c' ∈ openUL c) ∧ (n : ℕ∞) ≤ height ellOne A c := by
  intro n
  induction n with
  | zero =>
    intro C _ _ hcard _
    obtain ⟨c, rfl⟩ := Set.ncard_eq_one.1 hcard
    exact ⟨c, rfl, fun c' hc' hne => absurd hc' hne, by simp⟩
  | succ n ih =>
    intro C hC hch hcard hM
    have hCf : C.Finite := Set.finite_of_ncard_pos (by omega)
    have hCne : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨c, hcC, hmax⟩ := Set.exists_max_image C (fun z : Plane => z 0) hCf hCne
    have hUL : ∀ c' ∈ C, c' ≠ c → c' ∈ openUL c := fun c' hc' hne => by
      rcases hch c' hc' c hcC hne with h | h
      · exact ⟨h.1, h.2⟩
      · exact absurd (hmax c' hc') (not_le.2 h.1)
    have hC'card : (C \ {c}).ncard = n + 1 := by
      have := Set.ncard_sdiff_singleton_add_one hcC hCf
      omega
    obtain ⟨c', hc'C', -, hc'h⟩ := ih (C \ {c}) (sdiff_subset.trans hC)
      (fun a ha b hb hab => hch a ha.1 b hb.1 hab) hC'card (by omega)
    obtain ⟨-, hcS⟩ := hC hcC
    obtain ⟨⟨y1, hy1, hy1h⟩, ⟨y2, hy2, hy2h⟩, ⟨y3, hy3, hy3h⟩⟩ := hS c hcS
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ M := by exact_mod_cast (show n + 1 ≤ M by omega)
    refine ⟨c, hcC, hUL, ?_⟩
    exact succ_le_height hQ hA ⟨c', ⟨(hC hc'C'.1).1, hUL c' hc'C'.1 hc'C'.2⟩, hc'h⟩
      (exists_UR_of_wall hQ hA hy1 (hle.trans hy1h)) (exists_LL_of_wall hQ hA hy2 (hle.trans hy2h))
      (exists_LR_of_wall hQ hA hy3 (hle.trans hy3h))

/-- Chain climbing below walls (chains in `R₂`): walls in `UR`, `LL`, `UL`; the point with the smallest first
coordinate has all other points of the chain in its open quadrant `LR`. -/
lemma climb_LR (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) {M : ℕ} {S : Set Plane}
    (hS : ∀ c ∈ S, (∃ y ∈ openUR c, (M : ℕ∞) ≤ height ellOne A y) ∧
      (∃ y ∈ openLL c, (M : ℕ∞) ≤ height ellOne A y) ∧ (∃ y ∈ openUL c, (M : ℕ∞) ≤ height ellOne A y)) :
    ∀ n : ℕ, ∀ C ⊆ A ∩ S, IsAntidiagChain C → C.ncard = n + 1 → n + 1 ≤ M →
      ∃ c ∈ C, (∀ c' ∈ C, c' ≠ c → c' ∈ openLR c) ∧ (n : ℕ∞) ≤ height ellOne A c := by
  intro n
  induction n with
  | zero =>
    intro C _ _ hcard _
    obtain ⟨c, rfl⟩ := Set.ncard_eq_one.1 hcard
    exact ⟨c, rfl, fun c' hc' hne => absurd hc' hne, by simp⟩
  | succ n ih =>
    intro C hC hch hcard hM
    have hCf : C.Finite := Set.finite_of_ncard_pos (by omega)
    have hCne : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨c, hcC, hmin⟩ := Set.exists_min_image C (fun z : Plane => z 0) hCf hCne
    have hLR : ∀ c' ∈ C, c' ≠ c → c' ∈ openLR c := fun c' hc' hne => by
      rcases hch c' hc' c hcC hne with h | h
      · exact absurd (hmin c' hc') (not_le.2 h.1)
      · exact ⟨h.1, h.2⟩
    have hC'card : (C \ {c}).ncard = n + 1 := by
      have := Set.ncard_sdiff_singleton_add_one hcC hCf
      omega
    obtain ⟨c', hc'C', -, hc'h⟩ := ih (C \ {c}) (sdiff_subset.trans hC)
      (fun a ha b hb hab => hch a ha.1 b hb.1 hab) hC'card (by omega)
    obtain ⟨-, hcS⟩ := hC hcC
    obtain ⟨⟨y1, hy1, hy1h⟩, ⟨y2, hy2, hy2h⟩, ⟨y3, hy3, hy3h⟩⟩ := hS c hcS
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ M := by exact_mod_cast (show n + 1 ≤ M by omega)
    refine ⟨c, hcC, hLR, ?_⟩
    exact succ_le_height hQ hA (exists_UL_of_wall hQ hA hy3 (hle.trans hy3h))
      (exists_UR_of_wall hQ hA hy1 (hle.trans hy1h)) (exists_LL_of_wall hQ hA hy2 (hle.trans hy2h))
      ⟨c', ⟨(hC hc'C'.1).1, hLR c' hc'C'.1 hc'C'.2⟩, hc'h⟩

/-- (F2) for `UL`: `u_A(x) ≥ m` gives a strict anti-diagonal chain of `m` points of `A` in `UL(x)`. -/
lemma exists_chain_UL (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) :
    ∀ (m : ℕ) (x : Plane), (m : ℕ∞) ≤ height ellOne A x →
      ∃ C ⊆ A ∩ openUL x, IsAntidiagChain C ∧ C.Finite ∧ C.ncard = m := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨∅, empty_subset _, fun a ha => False.elim ha, finite_empty, ncard_empty _⟩
  | succ m ih =>
    intro x hx
    obtain ⟨⟨a, ⟨haA, haq⟩, hah⟩, -, -, -⟩ := exists_le_height_of_succ_le hQ hA hx
    obtain ⟨C, hC, hch, hCf, hcard⟩ := ih a hah
    have hnot : a ∉ C := fun h => lt_irrefl _ (hC h).2.1
    refine ⟨insert a C, ?_, ?_, hCf.insert a, ?_⟩
    · intro z hz
      rcases hz with rfl | hz
      · exact ⟨haA, haq⟩
      · exact ⟨(hC hz).1, openUL_trans haq (hC hz).2⟩
    · intro p hp q hq hpq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hpq
      · exact Or.inr ⟨(hC hq).2.1, (hC hq).2.2⟩
      · exact Or.inl ⟨(hC hp).2.1, (hC hp).2.2⟩
      · exact hch p hp q hq hpq
    · rw [Set.ncard_insert_of_notMem hnot hCf, hcard]

/-- (F2) for `LR`: `u_A(x) ≥ m` gives a strict anti-diagonal chain of `m` points of `A` in `LR(x)`. -/
lemma exists_chain_LR (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) :
    ∀ (m : ℕ) (x : Plane), (m : ℕ∞) ≤ height ellOne A x →
      ∃ C ⊆ A ∩ openLR x, IsAntidiagChain C ∧ C.Finite ∧ C.ncard = m := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨∅, empty_subset _, fun a ha => False.elim ha, finite_empty, ncard_empty _⟩
  | succ m ih =>
    intro x hx
    obtain ⟨-, -, -, ⟨a, ⟨haA, haq⟩, hah⟩⟩ := exists_le_height_of_succ_le hQ hA hx
    obtain ⟨C, hC, hch, hCf, hcard⟩ := ih a hah
    have hnot : a ∉ C := fun h => lt_irrefl _ (hC h).2.1
    refine ⟨insert a C, ?_, ?_, hCf.insert a, ?_⟩
    · intro z hz
      rcases hz with rfl | hz
      · exact ⟨haA, haq⟩
      · exact ⟨(hC hz).1, openLR_trans haq (hC hz).2⟩
    · intro p hp q hq hpq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hpq
      · exact Or.inl ⟨(hC hq).2.1, (hC hq).2.2⟩
      · exact Or.inr ⟨(hC hp).2.1, (hC hp).2.2⟩
      · exact hch p hp q hq hpq
    · rw [Set.ncard_insert_of_notMem hnot hCf, hcard]

lemma ncard_le_four {C S1 S2 S3 S4 : Set Plane} (hCf : C.Finite) (h : C ⊆ S1 ∪ S2 ∪ S3 ∪ S4) :
    C.ncard ≤ (C ∩ S1).ncard + (C ∩ S2).ncard + (C ∩ S3).ncard + (C ∩ S4).ncard := by
  have hsub : C ⊆ (C ∩ S1) ∪ (C ∩ S2) ∪ (C ∩ S3) ∪ (C ∩ S4) := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left]
    exact Set.subset_inter subset_rfl h
  have hfin : ((C ∩ S1) ∪ (C ∩ S2) ∪ (C ∩ S3) ∪ (C ∩ S4)).Finite :=
    (((hCf.inter_of_left _).union (hCf.inter_of_left _)).union (hCf.inter_of_left _)).union
      (hCf.inter_of_left _)
  have e1 := Set.ncard_le_ncard hsub hfin
  have e2 := Set.ncard_union_le ((C ∩ S1) ∪ (C ∩ S2) ∪ (C ∩ S3)) (C ∩ S4)
  have e3 := Set.ncard_union_le ((C ∩ S1) ∪ (C ∩ S2)) (C ∩ S3)
  have e4 := Set.ncard_union_le (C ∩ S1) (C ∩ S2)
  omega

lemma natCast_le_height_of_le_heightReal {A : Set Plane} (hA : A.Finite) {y : Plane} {M : ℕ}
    (h : (M : ℝ) ≤ heightReal ellOne A y) : (M : ℕ∞) ≤ height ellOne A y := by
  have h' : M ≤ (height ellOne A y).toNat := by unfold heightReal at h; exact_mod_cast h
  rw [← ENat.coe_toNat (height_ne_top hA y)]
  exact_mod_cast h'

lemma le_heightReal_of_natCast_le {A : Set Plane} (hA : A.Finite) {y : Plane} {m : ℕ}
    (h : (m : ℕ∞) ≤ height ellOne A y) : (m : ℝ) ≤ heightReal ellOne A y := by
  rw [← ENat.coe_toNat (height_ne_top hA y)] at h
  have h' : m ≤ (height ellOne A y).toNat := by exact_mod_cast h
  unfold heightReal
  exact_mod_cast h'

/-! ## The reduction of the bounds: geometry and analysis -/

lemma mem_rect_coords {a b c d : ℝ} {z : Plane} (h : z ∈ rect (pt a c) (pt b d)) :
    a ≤ z 0 ∧ z 0 ≤ b ∧ c ≤ z 1 ∧ z 1 ≤ d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [pt_zero, pt_one] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

lemma mem_rect_mk {a b c d : ℝ} {z : Plane} (h1 : a ≤ z 0) (h2 : z 0 ≤ b) (h3 : c ≤ z 1) (h4 : z 1 ≤ d) :
    z ∈ rect (pt a c) (pt b d) :=
  ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

lemma ball0_coords {z : Plane} (hz : z ∈ ball0) :
    -(1 / 10) ≤ z 0 ∧ z 0 ≤ 1 / 10 ∧ -(1 / 10) ≤ z 1 ∧ z 1 ≤ 1 / 10 := by
  have hn : ‖z‖ ≤ 1 / 10 := by simpa [ball0] using hz
  obtain ⟨a, b⟩ := abs_le.1 ((abs_coord_le z 0).trans hn)
  obtain ⟨c, d⟩ := abs_le.1 ((abs_coord_le z 1).trans hn)
  exact ⟨a, b, c, d⟩

lemma wallCentres_spec {w : Plane} (hw : w ∈ wallCentres) : w ∈ rationalPoints ∧ |w 0| ≤ 11 ∧ |w 1| ≤ 11 := by
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨⟨11, 11, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨-11, -11, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨6, 1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨⟨1, 6, by norm_num⟩, by norm_num, by norm_num⟩

lemma walls_of_R1 {c : Plane} (hc : c ∈ rect (pt (-1) 2) (pt 1 3)) :
    pt 11 11 ∈ openUR c ∧ pt (-11) (-11) ∈ openLL c ∧ pt 6 1 ∈ openLR c := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect_coords hc
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [pt_zero, pt_one] <;> linarith

lemma walls_of_R2 {c : Plane} (hc : c ∈ rect (pt 2 (-1)) (pt 3 1)) :
    pt 11 11 ∈ openUR c ∧ pt (-11) (-11) ∈ openLL c ∧ pt 1 6 ∈ openUL c := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect_coords hc
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [pt_zero, pt_one] <;> linarith

lemma walls_of_ball0 {x : Plane} (hx : x ∈ ball0) : pt 11 11 ∈ openUR x ∧ pt (-11) (-11) ∈ openLL x := by
  obtain ⟨h1, h2, h3, h4⟩ := ball0_coords hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [pt_zero, pt_one] <;> linarith

/-- The lower bound at `x ∈ B`: chains `C₁ ⊆ R₁ ∩ UL(x)`, `C₂ ⊆ R₂ ∩ LR(x)` of at most `M` points below walls of
height `≥ M` give `u_A(x) ≥ min(#C₁, #C₂)`. -/
lemma min_ncard_le_height (hQ : Prop43RefQuadrantHullStep) {A : Set Plane} (hA : A.Finite) {M : ℕ} {x : Plane}
    (hx : x ∈ ball0) (hw : ∀ w ∈ wallCentres, (M : ℕ∞) ≤ height ellOne A w) {C1 C2 : Set Plane}
    (hC1 : C1 ⊆ A ∩ rect (pt (-1) 2) (pt 1 3)) (hC1x : C1 ⊆ openUL x) (hch1 : IsAntidiagChain C1)
    (hC2 : C2 ⊆ A ∩ rect (pt 2 (-1)) (pt 3 1)) (hC2x : C2 ⊆ openLR x) (hch2 : IsAntidiagChain C2)
    (h1 : 1 ≤ C1.ncard) (h2 : 1 ≤ C2.ncard) (h1M : C1.ncard ≤ M) (h2M : C2.ncard ≤ M) :
    ((min C1.ncard C2.ncard : ℕ) : ℕ∞) ≤ height ellOne A x := by
  have hw3 : (M : ℕ∞) ≤ height ellOne A (pt 11 11) := hw _ (Or.inl rfl)
  have hw4 : (M : ℕ∞) ≤ height ellOne A (pt (-11) (-11)) := hw _ (Or.inr (Or.inl rfl))
  have hw5 : (M : ℕ∞) ≤ height ellOne A (pt 6 1) := hw _ (Or.inr (Or.inr (Or.inl rfl)))
  have hw6 : (M : ℕ∞) ≤ height ellOne A (pt 1 6) := hw _ (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨c, hcC, -, hch⟩ := climb_UL hQ hA (M := M) (S := rect (pt (-1) 2) (pt 1 3))
    (fun c hc => ⟨⟨_, (walls_of_R1 hc).1, hw3⟩, ⟨_, (walls_of_R1 hc).2.1, hw4⟩, ⟨_, (walls_of_R1 hc).2.2, hw5⟩⟩)
    (C1.ncard - 1) C1 hC1 hch1 (by omega) (by omega)
  obtain ⟨d, hdC, -, hdh⟩ := climb_LR hQ hA (M := M) (S := rect (pt 2 (-1)) (pt 3 1))
    (fun c hc => ⟨⟨_, (walls_of_R2 hc).1, hw3⟩, ⟨_, (walls_of_R2 hc).2.1, hw4⟩, ⟨_, (walls_of_R2 hc).2.2, hw6⟩⟩)
    (C2.ncard - 1) C2 hC2 hch2 (by omega) (by omega)
  set m := min C1.ncard C2.ncard with hmdef
  have hm1 : m ≤ C1.ncard := min_le_left _ _
  have hm2 : m ≤ C2.ncard := min_le_right _ _
  have hm0 : 1 ≤ m := le_min h1 h2
  have hk1 : m = (m - 1) + 1 := by omega
  have hkM : (((m - 1) + 1 : ℕ) : ℕ∞) ≤ M := by exact_mod_cast (show m - 1 + 1 ≤ M by omega)
  have hkc : ((m - 1 : ℕ) : ℕ∞) ≤ ((C1.ncard - 1 : ℕ) : ℕ∞) := by exact_mod_cast (show m - 1 ≤ C1.ncard - 1 by omega)
  have hkd : ((m - 1 : ℕ) : ℕ∞) ≤ ((C2.ncard - 1 : ℕ) : ℕ∞) := by exact_mod_cast (show m - 1 ≤ C2.ncard - 1 by omega)
  rw [hk1]
  exact succ_le_height hQ hA ⟨c, ⟨(hC1 hcC).1, hC1x hcC⟩, hkc.trans hch⟩
    (exists_UR_of_wall hQ hA (walls_of_ball0 hx).1 (hkM.trans hw3))
    (exists_LL_of_wall hQ hA (walls_of_ball0 hx).2 (hkM.trans hw4))
    ⟨d, ⟨(hC2 hdC).1, hC2x hdC⟩, hkd.trans hdh⟩

/-- Geometry of the upper bound: for `y₁ ≤ s ≤ 1/5` and `y₂ ≥ -1/5`, `UL(y) ∩ U` lies in the thickened `R₁` cut at
`s` and the first three background boxes. -/
lemma mem_cover_UL {y z : Plane} {s : ℝ} (hy0 : y 0 ≤ s) (hs : s ≤ 1 / 5) (hy1 : -(1 / 5) ≤ y 1)
    (hz : z ∈ openUL y) (hzU : z ∈ domain) :
    z ∈ rect (pt (-1 - margin) (2 - margin)) (pt s (3 + margin)) ∪ rect (pt (-20) (-1 / 5)) (pt (-1 - margin) 20) ∪
      rect (pt (-1 - margin) (-1 / 5)) (pt (1 / 5) (2 - margin)) ∪
        rect (pt (-1 - margin) (3 + margin)) (pt (1 / 5) 20) := by
  obtain ⟨hz0, hz1⟩ := hz
  obtain ⟨hu0, hu1⟩ := hzU
  have a0 := abs_lt.1 hu0
  have a1 := abs_lt.1 hu1
  by_cases c1 : z 0 ≤ -1 - margin
  · exact Or.inl (Or.inl (Or.inr (mem_rect_mk (by linarith) c1 (by linarith) (by linarith))))
  · push Not at c1
    by_cases c2 : z 1 < 2 - margin
    · exact Or.inl (Or.inr (mem_rect_mk c1.le (by linarith) (by linarith) c2.le))
    · push Not at c2
      by_cases c3 : z 1 ≤ 3 + margin
      · exact Or.inl (Or.inl (Or.inl (mem_rect_mk c1.le (by linarith) c2 c3)))
      · push Not at c3
        exact Or.inr (mem_rect_mk c1.le (by linarith) c3.le (by linarith))

/-- Geometry of the upper bound: for `y₂ ≤ s ≤ 1/5` and `y₁ ≥ -1/5`, `LR(y) ∩ U` lies in the thickened `R₂` cut at
`s` and the last three background boxes. -/
lemma mem_cover_LR {y z : Plane} {s : ℝ} (hy1 : y 1 ≤ s) (hs : s ≤ 1 / 5) (hy0 : -(1 / 5) ≤ y 0)
    (hz : z ∈ openLR y) (hzU : z ∈ domain) :
    z ∈ rect (pt (2 - margin) (-1 - margin)) (pt (3 + margin) s) ∪ rect (pt (-1 / 5) (-20)) (pt 20 (-1 - margin)) ∪
      rect (pt (-1 / 5) (-1 - margin)) (pt (2 - margin) (1 / 5)) ∪
        rect (pt (3 + margin) (-1 - margin)) (pt 20 (1 / 5)) := by
  obtain ⟨hz0, hz1⟩ := hz
  obtain ⟨hu0, hu1⟩ := hzU
  have a0 := abs_lt.1 hu0
  have a1 := abs_lt.1 hu1
  by_cases c1 : z 1 ≤ -1 - margin
  · exact Or.inl (Or.inl (Or.inr (mem_rect_mk (by linarith) (by linarith) (by linarith) c1)))
  · push Not at c1
    by_cases c2 : z 0 < 2 - margin
    · exact Or.inl (Or.inr (mem_rect_mk (by linarith) c2.le c1.le (by linarith)))
    · push Not at c2
      by_cases c3 : z 0 ≤ 3 + margin
      · exact Or.inl (Or.inl (Or.inl (mem_rect_mk c2 c3 c1.le (by linarith))))
      · push Not at c3
        exact Or.inr (mem_rect_mk c3.le (by linarith) c1.le (by linarith))

lemma rpow_neg_half_mul_sqrt {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt n = 1 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
  norm_num

lemma sqrt_le_of_le_sq' {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : Real.sqrt x ≤ c :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hc)

lemma sqrt_sub_ge {a h : ℝ} (hh : 0 ≤ h) (ha : h ≤ a) : Real.sqrt a - Real.sqrt h ≤ Real.sqrt (a - h) := by
  have h1 := Real.sq_sqrt (sub_nonneg.2 ha)
  have h2 := Real.sq_sqrt hh
  have h3 := Real.sqrt_nonneg (a - h)
  have h4 := Real.sqrt_nonneg h
  have : Real.sqrt a ≤ Real.sqrt (a - h) + Real.sqrt h :=
    sqrt_le_of_le_sq' (add_nonneg h3 h4) (by nlinarith [mul_nonneg h3 h4])
  linarith

lemma sqrt_add_le' {a D : ℝ} (ha : 1 / 4 ≤ a) (hD : 0 ≤ D) : Real.sqrt (a + D) ≤ Real.sqrt a + D := by
  have h1 := Real.sq_sqrt (show 0 ≤ a by linarith)
  have h2 : 1 / 2 ≤ Real.sqrt a := by
    have := Real.sqrt_le_sqrt ha
    rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  exact sqrt_le_of_le_sq' (add_nonneg (Real.sqrt_nonneg _) hD) (by nlinarith)

/-- The chain estimates of `Prop43RefAntidiagChainStep` (for `U = (-20, 20)²`) for one realization `(A n)_n`. -/
def ChainEstimates (f : Plane → ℝ) (A : ℕ → Set Plane) : Prop :=
  ∀ a b c d : ℝ, a < b → c < d → ∀ lam : ℝ, 0 ≤ lam → ∀ θ : ℝ, 0 < θ →
    ((∀ z ∈ rect (pt a c) (pt b d), z ∈ domain → f z ≤ lam) →
      ∀ᶠ n : ℕ in atTop, ∀ C ⊆ A n ∩ rect (pt a c) (pt b d), IsAntidiagChain C →
        (C.ncard : ℝ) ≤ (2 * Real.sqrt (lam * ((b - a) * (d - c))) + θ) * Real.sqrt n) ∧
    ((∀ z ∈ rect (pt a c) (pt b d), z ∈ domain ∧ lam ≤ f z) →
      ∀ᶠ n : ℕ in atTop, ∃ C ⊆ A n ∩ rect (pt a c) (pt b d), IsAntidiagChain C ∧ C.Finite ∧
        (2 * Real.sqrt (lam * ((b - a) * (d - c))) - θ) * Real.sqrt n ≤ C.ncard)

lemma chain_le_of_estimates {f : Plane → ℝ} {A : ℕ → Set Plane} (hE : ChainEstimates f A) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) {lam θ K : ℝ} (hlam : 0 ≤ lam) (hθ : 0 < θ)
    (hf : ∀ z ∈ rect (pt a c) (pt b d), z ∈ domain → f z ≤ lam)
    (hK : 2 * Real.sqrt (lam * ((b - a) * (d - c))) + θ ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ C ⊆ A n ∩ rect (pt a c) (pt b d), IsAntidiagChain C →
      (C.ncard : ℝ) ≤ K * Real.sqrt n := by
  filter_upwards [(hE a b c d hab hcd lam hlam θ hθ).1 hf] with n hn C hC hch
  exact (hn C hC hch).trans (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))

lemma chain_ge_of_estimates {f : Plane → ℝ} {A : ℕ → Set Plane} (hE : ChainEstimates f A) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) {lam θ K : ℝ} (hlam : 0 ≤ lam) (hθ : 0 < θ)
    (hf : ∀ z ∈ rect (pt a c) (pt b d), z ∈ domain ∧ lam ≤ f z)
    (hK : K ≤ 2 * Real.sqrt (lam * ((b - a) * (d - c))) - θ) :
    ∀ᶠ n : ℕ in atTop, ∃ C ⊆ A n ∩ rect (pt a c) (pt b d), IsAntidiagChain C ∧ C.Finite ∧
      K * Real.sqrt n ≤ C.ncard := by
  filter_upwards [(hE a b c d hab hcd lam hlam θ hθ).2 hf] with n ⟨C, hC, hch, hCf, hn⟩
  exact ⟨C, hC, hch, hCf, (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)).trans hn⟩

/-- The lower bound: eventually `ū_n(x) ≥ t` for every `t < √λ g(x)`, `x ∈ B`. -/
lemma lower_eventually (hQ : Prop43RefQuadrantHullStep) (hV : Prop43RefDensityValuesStep) {lam cw : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hsmall : 2 * Real.sqrt (2 * lam) ≤ cw / 2)
    {A : ℕ → Set Plane} (hA : ∀ n, (A n).Finite) (hE : ChainEstimates (density lam) A)
    (hwall : ∀ w ∈ wallCentres, ∀ᶠ n : ℕ in atTop, cw * Real.sqrt n ≤ heightReal ellOne (A n) w)
    {x : Plane} (hx : x ∈ ball0) {t : ℝ} (ht : t < Real.sqrt lam * lowerProfile x) :
    ∀ᶠ n : ℕ in atTop, t ≤ rescaledHeight ellOne n (A n) x := by
  by_cases ht0 : t ≤ 0
  · exact Filter.Eventually.of_forall fun n => ht0.trans (rescaledHeight_nonneg _ _ _ _)
  push Not at ht0
  obtain ⟨hV1, -, -, -⟩ := hV lam hlam hlam1
  obtain ⟨hx0, hx0', hx1, hx1'⟩ := ball0_coords hx
  have hcw : 0 < cw := by linarith [Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 2 * lam)]
  have hκ : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hε' : 0 < Real.sqrt lam * lowerProfile x - t := by linarith
  set κ := Real.sqrt lam with hκdef
  set ε' := κ * lowerProfile x - t with hε'def
  set h := min (1 / 2) ((ε' / (4 * κ)) ^ 2) with hhdef
  have h4κ : (0 : ℝ) < 4 * κ := mul_pos (by norm_num) hκ
  have hq : 0 < ε' / (4 * κ) := div_pos hε' h4κ
  have hε4 : 0 < ε' / 4 := div_pos hε' (by norm_num)
  have hh0 : 0 < h := lt_min (by norm_num) (pow_pos hq 2)
  have hh1 : h ≤ 1 / 2 := min_le_left _ _
  have hhsq : Real.sqrt h ≤ ε' / (4 * κ) := sqrt_le_of_le_sq' hq.le (min_le_right _ _)
  have hκh : κ * Real.sqrt h ≤ ε' / 4 := by
    have := (le_div_iff₀ h4κ).1 hhsq
    linarith
  have hprof0 : κ * lowerProfile x ≤ 2 * κ * Real.sqrt (1 + x 0) := by
    have := min_le_left (Real.sqrt (1 + x 0)) (Real.sqrt (1 + x 1))
    unfold lowerProfile; nlinarith
  have hprof1 : κ * lowerProfile x ≤ 2 * κ * Real.sqrt (1 + x 1) := by
    have := min_le_right (Real.sqrt (1 + x 0)) (Real.sqrt (1 + x 1))
    unfold lowerProfile; nlinarith
  have hB1 : ∀ z ∈ rect (pt (-1) 2) (pt (x 0 - h) 3), z ∈ domain ∧ lam ≤ density lam z := fun z hz => by
    obtain ⟨z1, z2, z3, z4⟩ := mem_rect_coords hz
    exact ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩,
      (hV1 z (Or.inl (mem_rect_mk z1 (by linarith) z3 z4))).ge⟩
  have hB2 : ∀ z ∈ rect (pt 2 (-1)) (pt 3 (x 1 - h)), z ∈ domain ∧ lam ≤ density lam z := fun z hz => by
    obtain ⟨z1, z2, z3, z4⟩ := mem_rect_coords hz
    exact ⟨⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩,
      (hV1 z (Or.inr (mem_rect_mk z1 z2 z3 (by linarith)))).ge⟩
  have hcut : ∀ s : ℝ, 1 / 2 ≤ 1 + s → t + ε' / 4 ≤ 2 * κ * Real.sqrt (1 + s) - ε' / 4 * 3 →
      t + ε' / 4 ≤ 2 * Real.sqrt (lam * ((s - h - -1) * (3 - 2))) - ε' / 4 := by
    intro s hs hts
    rw [show lam * ((s - h - -1) * (3 - 2)) = lam * (1 + s - h) by ring, Real.sqrt_mul hlam.le]
    have := sqrt_sub_ge hh0.le (show h ≤ 1 + s by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hκ.le, hκh]
  have hcut' : ∀ s : ℝ, 1 / 2 ≤ 1 + s → t + ε' / 4 ≤ 2 * κ * Real.sqrt (1 + s) - ε' / 4 * 3 →
      t + ε' / 4 ≤ 2 * Real.sqrt (lam * ((3 - 2) * (s - h - -1))) - ε' / 4 := by
    intro s hs hts
    rw [show (3 - 2) * (s - h - -1) = (s - h - -1) * (3 - 2) by ring]
    exact hcut s hs hts
  have e1 := chain_ge_of_estimates hE (a := -1) (b := x 0 - h) (c := 2) (d := 3) (by linarith) (by norm_num)
    hlam.le hε4 hB1 (K := t + ε' / 4) (hcut _ (by linarith) (by linarith))
  have e2 := chain_ge_of_estimates hE (a := 2) (b := 3) (c := -1) (d := x 1 - h) (by norm_num) (by linarith)
    hlam.le hε4 hB2 (K := t + ε' / 4) (hcut' _ (by linarith) (by linarith))
  have hR : 2 * Real.sqrt (lam * ((1 - -1) * (3 - 2))) + cw / 4 ≤ cw := by
    rw [show lam * ((1 - -1) * (3 - 2)) = 2 * lam by ring]; linarith
  have hR' : 2 * Real.sqrt (lam * ((3 - 2) * (1 - -1))) + cw / 4 ≤ cw := by
    rw [show lam * ((3 - 2) * (1 - -1)) = 2 * lam by ring]; linarith
  have hcw4 : (0 : ℝ) < cw / 4 := div_pos hcw (by norm_num)
  have u1 := chain_le_of_estimates hE (a := -1) (b := 1) (c := 2) (d := 3) (by norm_num) (by norm_num)
    hlam.le hcw4 (fun z hz _ => (hV1 z (Or.inl hz)).le) hR
  have u2 := chain_le_of_estimates hE (a := 2) (b := 3) (c := -1) (d := 1) (by norm_num) (by norm_num)
    hlam.le hcw4 (fun z hz _ => (hV1 z (Or.inr hz)).le) hR'
  have hwf : wallCentres.Finite :=
    (((Set.finite_singleton (pt 1 6)).insert (pt 6 1)).insert (pt (-11) (-11))).insert (pt 11 11)
  have hw := (Filter.eventually_all_finite hwf).2 hwall
  filter_upwards [e1, e2, u1, u2, hw, eventually_ge_atTop 1] with n he1 he2 hu1 hu2 hwn hn
  obtain ⟨C1, hC1, hch1, -, hC1n⟩ := he1
  obtain ⟨C2, hC2, hch2, -, hC2n⟩ := he2
  have hsq : 1 ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    rwa [Real.sqrt_one] at this
  set M := ⌊cw * Real.sqrt n⌋₊ with hMdef
  have hMw : ∀ w ∈ wallCentres, (M : ℕ∞) ≤ height ellOne (A n) w := fun w hw' =>
    natCast_le_height_of_le_heightReal (hA n)
      ((Nat.floor_le (mul_nonneg hcw.le (Real.sqrt_nonneg _))).trans (hwn w hw'))
  have hsub1 : C1 ⊆ A n ∩ rect (pt (-1) 2) (pt 1 3) := fun z hz => by
    obtain ⟨hzA, hzr⟩ := hC1 hz
    obtain ⟨z1, z2, z3, z4⟩ := mem_rect_coords hzr
    exact ⟨hzA, mem_rect_mk z1 (by linarith) z3 z4⟩
  have hsub2 : C2 ⊆ A n ∩ rect (pt 2 (-1)) (pt 3 1) := fun z hz => by
    obtain ⟨hzA, hzr⟩ := hC2 hz
    obtain ⟨z1, z2, z3, z4⟩ := mem_rect_coords hzr
    exact ⟨hzA, mem_rect_mk z1 z2 z3 (by linarith)⟩
  have hx1s : C1 ⊆ openUL x := fun z hz => by
    obtain ⟨z1, z2, z3, z4⟩ := mem_rect_coords (hC1 hz).2
    exact ⟨by linarith, by linarith⟩
  have hx2s : C2 ⊆ openLR x := fun z hz => by
    obtain ⟨z1, z2, z3, z4⟩ := mem_rect_coords (hC2 hz).2
    exact ⟨by linarith, by linarith⟩
  have hT : 0 < (t + ε' / 4) * Real.sqrt n := mul_pos (by linarith) (by linarith)
  have hc1 : 1 ≤ C1.ncard := by
    have : (0 : ℝ) < C1.ncard := hT.trans_le hC1n
    exact_mod_cast this
  have hc2 : 1 ≤ C2.ncard := by
    have : (0 : ℝ) < C2.ncard := hT.trans_le hC2n
    exact_mod_cast this
  have hc1M : C1.ncard ≤ M := Nat.le_floor (hu1 C1 hsub1 hch1)
  have hc2M : C2.ncard ≤ M := Nat.le_floor (hu2 C2 hsub2 hch2)
  have hheight := le_heightReal_of_natCast_le (hA n)
    (min_ncard_le_height hQ (hA n) hx hMw hsub1 hx1s hch1 hsub2 hx2s hch2 hc1 hc2 hc1M hc2M)
  have hmin : (t + ε' / 4) * Real.sqrt n ≤ ((min C1.ncard C2.ncard : ℕ) : ℝ) := by
    rw [Nat.cast_min]; exact le_min hC1n hC2n
  have hpow := rpow_neg_half_mul_sqrt hn
  have hpow0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  unfold rescaledHeight
  calc t ≤ t + ε' / 4 := by linarith
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((t + ε' / 4) * Real.sqrt n) := by
        rw [mul_comm (t + ε' / 4), ← mul_assoc, hpow, one_mul]
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * heightReal ellOne (A n) x :=
        mul_le_mul_of_nonneg_left (hmin.trans hheight) hpow0

lemma bg_bound {lam S c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (hS : bgRatio * S ≤ c ^ 2) :
    2 * Real.sqrt (lam * bgRatio * S) + Real.sqrt lam / 10000 ≤
      2 * Real.sqrt lam * c + Real.sqrt lam / 10000 := by
  rw [mul_assoc, Real.sqrt_mul hlam.le]
  nlinarith [mul_le_mul_of_nonneg_left (sqrt_le_of_le_sq' hc hS) (Real.sqrt_nonneg lam)]

/-- The upper bound: eventually, for all `y` with `|y - x| ≤ 10⁻⁴`, `ū_n(y) ≤ √λ (g(x) + 1/200)`, `x ∈ B`: by
(F2) `u_n(y)` is at most the length of a chain in `UL(y)` (resp. `LR(y)`), which is covered by the thickened `R₁`
(resp. `R₂`) and three background boxes. -/
lemma upper_eventually (hQ : Prop43RefQuadrantHullStep) (hV : Prop43RefDensityValuesStep) {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) {A : ℕ → Set Plane} (hA : ∀ n, (A n).Finite)
    (hAU : ∀ n, A n ⊆ domain) (hE : ChainEstimates (density lam) A) {x : Plane} (hx : x ∈ ball0) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Plane, ‖y - x‖ ≤ 1 / 10000 →
      rescaledHeight ellOne n (A n) y ≤ Real.sqrt lam * (lowerProfile x + 1 / 200) := by
  obtain ⟨-, hV2, hV3, -⟩ := hV lam hlam hlam1
  obtain ⟨hx0, hx0', hx1, hx1'⟩ := ball0_coords hx
  have hm : margin = 1 / 10000 := rfl
  have hκ : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hbg : (0 : ℝ) < bgRatio := by norm_num [bgRatio]
  have hlb : 0 ≤ lam * bgRatio := (mul_pos hlam hbg).le
  have hθ : 0 < Real.sqrt lam / 10000 := div_pos hκ (by norm_num)
  have fG : ∀ z ∈ backgroundBoxes, z ∈ domain → density lam z ≤ lam * bgRatio :=
    fun z hz _ => (hV3 z (Or.inl hz)).le
  have fR1 : ∀ z ∈ rect (pt (-1 - margin) (2 - margin)) (pt (x 0 + 1 / 10000) (3 + margin)),
      z ∈ domain → density lam z ≤ lam := fun z hz _ => by
    obtain ⟨z1, z2, z3, z4⟩ := mem_rect_coords hz
    exact hV2 z (Or.inl (mem_rect_mk z1 (by linarith) z3 z4))
  have fR2 : ∀ z ∈ rect (pt (2 - margin) (-1 - margin)) (pt (3 + margin) (x 1 + 1 / 10000)),
      z ∈ domain → density lam z ≤ lam := fun z hz _ => by
    obtain ⟨z1, z2, z3, z4⟩ := mem_rect_coords hz
    exact hV2 z (Or.inr (mem_rect_mk z1 z2 z3 (by linarith)))
  have hK1 : 2 * Real.sqrt (lam * ((x 0 + 1 / 10000 - (-1 - margin)) * (3 + margin - (2 - margin)))) +
      Real.sqrt lam / 10000 ≤ 2 * Real.sqrt lam * (Real.sqrt (1 + x 0) + 1 / 2000) + Real.sqrt lam / 10000 := by
    have : Real.sqrt ((x 0 + 1 / 10000 - (-1 - margin)) * (3 + margin - (2 - margin))) ≤
        Real.sqrt (1 + x 0) + 1 / 2000 :=
      (Real.sqrt_le_sqrt (by rw [hm]; nlinarith)).trans (sqrt_add_le' (by linarith) (by norm_num))
    rw [Real.sqrt_mul hlam.le]
    nlinarith [mul_le_mul_of_nonneg_left this hκ.le]
  have hK2 : 2 * Real.sqrt (lam * ((3 + margin - (2 - margin)) * (x 1 + 1 / 10000 - (-1 - margin)))) +
      Real.sqrt lam / 10000 ≤ 2 * Real.sqrt lam * (Real.sqrt (1 + x 1) + 1 / 2000) + Real.sqrt lam / 10000 := by
    have : Real.sqrt ((3 + margin - (2 - margin)) * (x 1 + 1 / 10000 - (-1 - margin))) ≤
        Real.sqrt (1 + x 1) + 1 / 2000 :=
      (Real.sqrt_le_sqrt (by rw [hm]; nlinarith)).trans (sqrt_add_le' (by linarith) (by norm_num))
    rw [Real.sqrt_mul hlam.le]
    nlinarith [mul_le_mul_of_nonneg_left this hκ.le]
  have b1 := chain_le_of_estimates hE (a := -1 - margin) (b := x 0 + 1 / 10000) (c := 2 - margin)
    (d := 3 + margin) (by linarith) (by linarith) hlam.le hθ fR1 hK1
  have g1 := chain_le_of_estimates hE (a := -20) (b := -1 - margin) (c := -1 / 5) (d := 20)
    (by linarith) (by norm_num) hlb hθ
    (fun z hz hzU => fG z (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))) hzU)
    (bg_bound (c := 2 / 10000) hlam (by norm_num) (by rw [hm]; norm_num [bgRatio]))
  have g2 := chain_le_of_estimates hE (a := -1 - margin) (b := 1 / 5) (c := -1 / 5) (d := 2 - margin)
    (by linarith) (by linarith) hlb hθ
    (fun z hz hzU => fG z (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))) hzU)
    (bg_bound (c := 2 / 100000) hlam (by norm_num) (by rw [hm]; norm_num [bgRatio]))
  have g3 := chain_le_of_estimates hE (a := -1 - margin) (b := 1 / 5) (c := 3 + margin) (d := 20)
    (by linarith) (by linarith) hlb hθ
    (fun z hz hzU => fG z (Or.inl (Or.inl (Or.inl (Or.inr hz)))) hzU)
    (bg_bound (c := 5 / 100000) hlam (by norm_num) (by rw [hm]; norm_num [bgRatio]))
  have b2 := chain_le_of_estimates hE (a := 2 - margin) (b := 3 + margin) (c := -1 - margin)
    (d := x 1 + 1 / 10000) (by linarith) (by linarith) hlam.le hθ fR2 hK2
  have g4 := chain_le_of_estimates hE (a := -1 / 5) (b := 20) (c := -20) (d := -1 - margin)
    (by norm_num) (by linarith) hlb hθ
    (fun z hz hzU => fG z (Or.inl (Or.inl (Or.inr hz))) hzU)
    (bg_bound (c := 2 / 10000) hlam (by norm_num) (by rw [hm]; norm_num [bgRatio]))
  have g5 := chain_le_of_estimates hE (a := -1 / 5) (b := 2 - margin) (c := -1 - margin) (d := 1 / 5)
    (by linarith) (by linarith) hlb hθ
    (fun z hz hzU => fG z (Or.inl (Or.inr hz)) hzU)
    (bg_bound (c := 2 / 100000) hlam (by norm_num) (by rw [hm]; norm_num [bgRatio]))
  have g6 := chain_le_of_estimates hE (a := 3 + margin) (b := 20) (c := -1 - margin) (d := 1 / 5)
    (by linarith) (by linarith) hlb hθ
    (fun z hz hzU => fG z (Or.inr hz) hzU)
    (bg_bound (c := 5 / 100000) hlam (by norm_num) (by rw [hm]; norm_num [bgRatio]))
  filter_upwards [b1, g1, g2, g3, b2, g4, g5, g6, eventually_ge_atTop 1]
    with n hb1 hg1 hg2 hg3 hb2 hg4 hg5 hg6 hn y hy
  have hy0 : |y 0 - x 0| ≤ 1 / 10000 := by
    have := abs_coord_le (y - x) 0
    rw [PiLp.sub_apply] at this
    linarith
  have hy1 : |y 1 - x 1| ≤ 1 / 10000 := by
    have := abs_coord_le (y - x) 1
    rw [PiLp.sub_apply] at this
    linarith
  obtain ⟨hy0a, hy0b⟩ := abs_le.1 hy0
  obtain ⟨hy1a, hy1b⟩ := abs_le.1 hy1
  have hmy : (((height ellOne (A n) y).toNat : ℕ) : ℕ∞) ≤ height ellOne (A n) y :=
    (ENat.coe_toNat (height_ne_top (hA n) y)).le
  obtain ⟨C, hC, hch, hCf, hCn⟩ := exists_chain_UL hQ (hA n) _ y hmy
  obtain ⟨D, hD, hchD, hDf, hDn⟩ := exists_chain_LR hQ (hA n) _ y hmy
  have hcovC := ncard_le_four hCf (fun z hz => mem_cover_UL (s := x 0 + 1 / 10000) (by linarith)
    (by linarith) (by linarith) (hC hz).2 (hAU n (hC hz).1))
  have hcovD := ncard_le_four hDf (fun z hz => mem_cover_LR (s := x 1 + 1 / 10000) (by linarith)
    (by linarith) (by linarith) (hD hz).2 (hAU n (hD hz).1))
  have eC := (Nat.cast_le (α := ℝ)).2 hcovC
  have eD := (Nat.cast_le (α := ℝ)).2 hcovD
  push_cast at eC eD
  have p1 := hb1 (C ∩ _) (fun z hz => ⟨(hC hz.1).1, hz.2⟩) (fun a ha b hb hab => hch a ha.1 b hb.1 hab)
  have p2 := hg1 (C ∩ _) (fun z hz => ⟨(hC hz.1).1, hz.2⟩) (fun a ha b hb hab => hch a ha.1 b hb.1 hab)
  have p3 := hg2 (C ∩ _) (fun z hz => ⟨(hC hz.1).1, hz.2⟩) (fun a ha b hb hab => hch a ha.1 b hb.1 hab)
  have p4 := hg3 (C ∩ _) (fun z hz => ⟨(hC hz.1).1, hz.2⟩) (fun a ha b hb hab => hch a ha.1 b hb.1 hab)
  have q1 := hb2 (D ∩ _) (fun z hz => ⟨(hD hz.1).1, hz.2⟩) (fun a ha b hb hab => hchD a ha.1 b hb.1 hab)
  have q2 := hg4 (D ∩ _) (fun z hz => ⟨(hD hz.1).1, hz.2⟩) (fun a ha b hb hab => hchD a ha.1 b hb.1 hab)
  have q3 := hg5 (D ∩ _) (fun z hz => ⟨(hD hz.1).1, hz.2⟩) (fun a ha b hb hab => hchD a ha.1 b hb.1 hab)
  have q4 := hg6 (D ∩ _) (fun z hz => ⟨(hD hz.1).1, hz.2⟩) (fun a ha b hb hab => hchD a ha.1 b hb.1 hab)
  have hk := mul_nonneg hκ.le (Real.sqrt_nonneg (n : ℝ))
  have hhC : heightReal ellOne (A n) y = (C.ncard : ℝ) := by rw [hCn]; rfl
  have hhD : heightReal ellOne (A n) y = (D.ncard : ℝ) := by rw [hDn]; rfl
  have hUL : heightReal ellOne (A n) y ≤
      (2 * Real.sqrt lam * Real.sqrt (1 + x 0) + Real.sqrt lam / 200) * Real.sqrt n := by
    rw [hhC]; linarith [eC, p1, p2, p3, p4, hk]
  have hLR : heightReal ellOne (A n) y ≤
      (2 * Real.sqrt lam * Real.sqrt (1 + x 1) + Real.sqrt lam / 200) * Real.sqrt n := by
    rw [hhD]; linarith [eD, q1, q2, q3, q4, hk]
  have hpow := rpow_neg_half_mul_sqrt hn
  have hpow0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have key : ∀ B : ℝ, heightReal ellOne (A n) y ≤ B * Real.sqrt n → rescaledHeight ellOne n (A n) y ≤ B :=
    fun B hB => by
      unfold rescaledHeight
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * heightReal ellOne (A n) y ≤
            (n : ℝ) ^ (-(1 / 2 : ℝ)) * (B * Real.sqrt n) := mul_le_mul_of_nonneg_left hB hpow0
        _ = B := by rw [mul_comm B, ← mul_assoc, hpow, one_mul]
  rcases le_total (Real.sqrt (1 + x 0)) (Real.sqrt (1 + x 1)) with h | h
  · have e : Real.sqrt lam * (lowerProfile x + 1 / 200) =
        2 * Real.sqrt lam * Real.sqrt (1 + x 0) + Real.sqrt lam / 200 := by
      rw [lowerProfile, min_eq_left h]; ring
    rw [e]; exact key _ hUL
  · have e : Real.sqrt lam * (lowerProfile x + 1 / 200) =
        2 * Real.sqrt lam * Real.sqrt (1 + x 1) + Real.sqrt lam / 200 := by
      rw [lowerProfile, min_eq_right h]; ring
    rw [e]; exact key _ hLR

lemma coe_le_upperHalfRelaxedLimit_of_eventually {u : ℕ → Plane → ℝ} {x : Plane} {a : ℝ}
    (h : ∀ t < a, ∀ᶠ n : ℕ in atTop, t ≤ u n x) : (a : EReal) ≤ upperHalfRelaxedLimit u x := by
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro z hz
  rw [EReal.coe_lt_coe_iff] at hz
  rw [upperHalfRelaxedLimit_eq_iInf_relaxedSup]
  refine le_iInf₂ fun δ hδ => ?_
  obtain ⟨n, hzn, hn1, hninv⟩ := ((h z hz).and (eventually_one_le_and_inv_le hδ)).exists
  exact (EReal.coe_le_coe_iff.2 hzn).trans
    (coe_le_relaxedSup hn1 (by rw [sub_self, norm_zero, zero_add]; exact hninv))

lemma upperHalfRelaxedLimit_le_of_eventually {u : ℕ → Plane → ℝ} {x : Plane} {b δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (h : ∀ᶠ n : ℕ in atTop, ∀ y : Plane, ‖y - x‖ ≤ δ₁ → u n y ≤ b) :
    upperHalfRelaxedLimit u x ≤ (b : EReal) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hδ : 0 < min δ₁ ((N : ℝ) + 1)⁻¹ := lt_min hδ₁ (by positivity)
  refine (upperHalfRelaxedLimit_le_relaxedSup hδ).trans (iSup₂_le fun n hn => iSup₂_le fun y hy => ?_)
  have h1 := min_le_left δ₁ ((N : ℝ) + 1)⁻¹
  have h2 := min_le_right δ₁ ((N : ℝ) + 1)⁻¹
  have h3 := norm_nonneg (y - x)
  have h4 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have hn' : N + 1 ≤ n := succ_le_of_inv_le hn (by linarith)
  exact EReal.coe_le_coe_iff.2 (hN n (by omega) y (by linarith))

/-- **The bounds on `B` from the steps** (lower and upper bound), with `λ = min(1, c²/64)` for the wall
constant `c` of `Prop43RefWallStep` (so `2 √(2λ) ≤ c/2`: the chains in `R₁`, `R₂` are shorter than the walls are
high). A.s. the chain estimates hold, the walls are high, and every `X_{nf}` is a finite subset of `U`. -/
theorem prop43RefBoundsStep_of_steps (hQ : Prop43RefQuadrantHullStep) (hD : Prop43RefDensityStep)
    (hV : Prop43RefDensityValuesStep) (hC : Prop43RefAntidiagChainStep.{u}) (hW : Prop43RefWallStep.{u}) :
    Prop43RefBoundsStep.{u} := by
  obtain ⟨cw, hcw, hW'⟩ := hW
  have hlam : 0 < min 1 (cw ^ 2 / 64) := lt_min one_pos (by positivity)
  have hlam1 : min 1 (cw ^ 2 / 64) ≤ 1 := min_le_left _ _
  have hsmall : 2 * Real.sqrt (2 * min 1 (cw ^ 2 / 64)) ≤ cw / 2 := by
    have h1 : 2 * min 1 (cw ^ 2 / 64) ≤ (cw / 4) ^ 2 := by
      have := min_le_right 1 (cw ^ 2 / 64)
      nlinarith
    have := sqrt_le_of_le_sq' (by positivity) h1
    linarith
  refine ⟨min 1 (cw ^ 2 / 64), hlam, hlam1, ?_⟩
  intro Ω _ P _ X hX
  set lam := min 1 (cw ^ 2 / 64) with hlamdef
  obtain ⟨hadm, -⟩ := hD lam hlam hlam1
  obtain ⟨-, -, -, hV4⟩ := hV lam hlam hlam1
  have hcompl : ∀ n : ℕ, poissonIntensity domain (fun x => (n : ℝ) * density lam x) domainᶜ = 0 := fun n =>
    withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply isOpen_domain.measurableSet.compl, Set.compl_inter_self, measure_empty])
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    rw [ae_all_iff]
    intro n
    filter_upwards [(hX n).ae_finite_inter MeasurableSet.univ
      (hadm.poissonIntensity_lt_top isBounded_domain n univ)] with ω hω
    simpa using hω
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ domain := by
    rw [ae_all_iff]
    intro n
    filter_upwards [(hX n).ae_inter_eq_empty_of_measure_eq_zero isOpen_domain.measurableSet.compl
      (hcompl n)] with ω hω z hz
    by_contra hzU
    have hmem : z ∈ X n ω ∩ domainᶜ := ⟨hz, hzU⟩
    rw [hω] at hmem
    exact hmem
  filter_upwards [hC domain (density lam) isOpen_domain isBounded_domain hadm Ω P X hX,
    hW' domain (density lam) isOpen_domain isBounded_domain hadm Ω P X hX, hfin, hsub]
    with ω hCω hWω hfinω hsubω
  have hwall : ∀ w ∈ wallCentres, ∀ᶠ n : ℕ in atTop, cw * Real.sqrt n ≤ heightReal ellOne (X n ω) w := by
    intro w hw
    obtain ⟨hwr, hw0, hw1⟩ := wallCentres_spec hw
    have hbox : w +ᵥ rect (pt (-(1 / 2)) (-(1 / 2))) (pt (1 / 2) (1 / 2)) ⊆
        {z | z ∈ domain ∧ 1 / 2 < density lam z} := fun z hz => by
      refine ⟨?_, by rw [hV4 w hw z hz]; norm_num⟩
      obtain ⟨q, hq, rfl⟩ := hz
      obtain ⟨q1, q2, q3, q4⟩ := mem_rect_coords hq
      have e0 : (w +ᵥ q) 0 = w 0 + q 0 := rfl
      have e1 : (w +ᵥ q) 1 = w 1 + q 1 := rfl
      obtain ⟨a0, a1⟩ := abs_le.1 hw0
      obtain ⟨b0, b1⟩ := abs_le.1 hw1
      exact ⟨abs_lt.2 ⟨by rw [e0]; linarith, by rw [e0]; linarith⟩,
        abs_lt.2 ⟨by rw [e1]; linarith, by rw [e1]; linarith⟩⟩
    have hw0' : w ∈ w +ᵥ rect (pt (-(1 / 2)) (-(1 / 2))) (pt (1 / 2) (1 / 2)) :=
      ⟨0, mem_rect_mk (by norm_num) (by norm_num) (by norm_num) (by norm_num), add_zero w⟩
    exact hWω w hwr (hV4 w hw w hw0') hbox
  intro x hx
  exact ⟨coe_le_upperHalfRelaxedLimit_of_eventually fun t ht =>
      lower_eventually hQ hV hlam hlam1 hsmall hfinω hCω hwall hx ht,
    upperHalfRelaxedLimit_le_of_eventually (by norm_num : (0 : ℝ) < 1 / 10000)
      (upper_eventually hQ hV hlam hlam1 hfinω hsubω hCω hx)⟩

end Prop43Refutation

end ParetoPeeling
