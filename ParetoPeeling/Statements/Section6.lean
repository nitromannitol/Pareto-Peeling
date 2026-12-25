import ParetoPeeling.Defs.NDS
import ParetoPeeling.Defs.Norm
import ParetoPeeling.Defs.Poisson
import ParetoPeeling.Defs.Viscosity

/-!
# Section 6: conditional supersolution proof (statements)

One `def <Name>Stmt : Prop` per numbered result of Section 6 of the paper,
with their printed numbers:
* `Prop61ConditionalSupersolutionStmt` — Proposition 6.1 (`prop:conditional-supersolution`);
* `Lemma61LegendreConvexStmt` — Lemma 6.1 (`lemma:legendre-convex`);
* `Lemma62ConeReductionStmt` — Lemma 6.2 (`lemma:cone-reduction`);
* `Lemma63ForcePeelStmt` — Lemma 6.3 (`lemma:force-peel`), as printed (false, see below);
* `Lemma63ForcePeelCorrectedStmt` — Lemma 6.3 with strict chains in the open rectangle.

Definitions introduced here: the function `h` of Lemma 6.1 (`legendreH`), the Legendre transform of
eq. `eq:legendre-rep` (`legendreTransform`), the `Q_p`-flattened norm ball, norm and Pareto hull
(`PlanarNorm.flattenedBall`, `PlanarNorm.flattenedNorm`, `PlanarNorm.flattenedParetoHull`).

**The random setting** of Proposition 6.1 is that of `ParetoPeeling.Statements.Section4` (Propositions 4.3 and 4.4): an
arbitrary sequence `X : ℕ → Ω → Set Plane` on one probability space with each `X n` an `IsPoissonPointProcess` of
mean measure `poissonIntensity U (n f)`, `ū_n = rescaledHeight φ n (X n ω)`, and `u_* = lowerHalfRelaxedLimit ū`
(eq. `eq:lower-half-relaxed`), `EReal`-valued. The standing assumptions "`U` bounded, open" and
"`f` bounded, strictly positive, continuous in `U`" (`IsAdmissibleDensity`) are stated. Eq.
`eq:linear-assumption` is not: the printed proposition does not assume it, and its proof does not
use it (it is only needed for the gradient control of Section 7).

**Translates.** `x + S` is `x +ᵥ S` and `x - S` is `x +ᵥ -S` (pointwise operations on `Set Plane`), as in
`ParetoPeeling.Statements.Section7`.

**Reported issues.**
* Lemma 6.3 is false as printed: if `x ∈ A`, then `z = x` gives `R_z ∩ A = {x}`, `ℓ = 1`, and the
  conclusion reads `u_A(x) + 1 ≤ u_A(x)`. The hypotheses are satisfiable with `x ∈ A`: `φ = ℓ¹`, `p = (-1, 1) ∈ 𝒩*`
  (then `Q_p = [0,∞)²`, `𝒬_p = (-∞,0] × [0,∞)`),
  `A = {0, (2,2), (1/2,2), (2,1/2), (-2,1/2), (-2,2), (1/2,-2), (2,-2)}`, `x = z = 0`, `y_1 = (1,1)`,
  `y_2^+ = (-1,1)`, `y_2^- = (1,-1)`. For `ℓ¹` the flat cones are the four closed quadrants, so by Theorem 2.1
  `x ∈ int 𝒫(A)` iff `A` meets the four open quadrants at `x`: this holds at `y_1, y_2^±` (so `u_A ≥ 1` there), and
  fails at `0` (no point of `A` in `(-∞,0)²`), so `u_A(0) = 0`. Non-strict chains break it too: a `≤`-chain may
  contain points on one vertical line, which the dynamic programming step of the proof cannot separate.
  The proof's step `u_A(x_{i+1}) ≥ min(u_A(x_i) + 1, u_A(x) + 1)` needs `x_i ∈ x_{i+1} - int(Q_p)`, i.e. a strict
  chain in the open rectangle; the step `i = 0` only yields `u_A(x_1) ≥ min(u_A(z), u_A(x) + 1)` (`z ∉ A` in
  general), which is what the conclusion `u_A(z) + n ≤ u_A(x)` needs. `Lemma63ForcePeelCorrectedStmt` uses the
  longest strict chain in `int(R_z) ∩ A`. Its consumer (proof of Proposition 6.1) is unaffected: a.s. no
  two points of `X_{nf}` share a coordinate, so `ℓ(R ∩ X_{nf})` exceeds the longest strict chain in `int(R) ∩ X_{nf}`
  by at most the number of points of `X_{nf}` on `∂R`, which is `≤ 4`.
* Proof of Lemma 6.2(i): the two cases are swapped. With the convention `w_p × v_p > 0`,
  `𝒬_{p'} ⊆ Q_p` gives `𝒬_p ⊆ -Q_{p'}`, so it is `y_2^-` that lies in `x + int(Q_{p'})` (e.g. `φ = ℓ^∞`, `p = (1,0)`,
  `p' = (0,-1)`: `𝒬_{p'} = Q_p` is the lower quadrant, `Q_{p'}` the left one, `𝒬_p` the right one). The statement is
  unaffected (one of `y_2^±` works in each case).
* Typos: eq. `eq:legendre-rep` writes `p(a,b)` for `h(a,b)`; Lemma 6.1 writes `a, b ∈ [0,∞)²` for
  `(a,b) ∈ [0,∞)²`; eqs. `eq:height-function-lower-bound` and `eq:test-function-lower-bound`
  write `u_*(x₀ - ζz)`, `ψ(x₀ - ζz)` for `u_*(x₀ + ζz)`, `ψ(x₀ + ζz)` (the rectangle is `x₀^{(n)} + [ζz, 0]`,
  `z ≤ 0`).
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

universe u

/-! ## Proposition 6.1 -/

/-- **Proposition 6.1** (`prop:conditional-supersolution`):
on an event of probability 1, if `x₀ ∈ U`, `ψ` is a smooth function touching the lower half-relaxed
limit `u_*` from below at `x₀`, and eq. `eq:supersolution-gradient-assumption` `H̄_φ(Dψ(x₀)) > 0` holds, then
`H̄_φ(Dψ(x₀)) ≥ f(x₀)`.

The event is uniform in `x₀` and `ψ` (they are quantified inside `∀ᵐ ω`). `u_*` is `EReal`-valued; touching from
below (`TouchesFromBelowEReal`, Definition 4.1) forces `u_*(x₀)` to be finite. `H̄_φ` is `PlanarNorm.effHamiltonian`,
finite by Proposition 2.6, so its junk value is not hit. Conventions as in `Prop44SupersolutionStmt`. -/
def Prop61ConditionalSupersolutionStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U →
    IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
        TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
        0 < φ.effHamiltonian (gradient ψ x₀) →
        f x₀ ≤ φ.effHamiltonian (gradient ψ x₀)

/-! ## Legendre transform (Section 6.1) -/

/-- The function `h : ℝ² → (-∞, 0] ∪ {∞}` of Lemma 6.1 (`lemma:legendre-convex`):
`h(a,b) = -√(ab)` if `(a,b) ∈ [0,∞)²`, `h(a,b) = +∞` otherwise. Here `(a,b) = (x 0, x 1)`. -/
noncomputable def legendreH (x : Plane) : EReal :=
  if 0 ≤ x 0 ∧ 0 ≤ x 1 then ((-Real.sqrt (x 0 * x 1) : ℝ) : EReal) else ⊤

/-- The **Legendre transform** of `g : ℝ² → ℝ ∪ {±∞}` (eq. `eq:legendre-rep`):
`g*(c,d) = sup {ca + db - g(a,b) | (a,b) ∈ ℝ²}`, with `(c,d) = (ξ 0, ξ 1)`, `(a,b) = (x 0, x 1)`.
The supremum is taken in `EReal`, so no junk value is involved; where `g = +∞` the term is `-∞`, so for `g = h`
only `a, b ≥ 0` contribute (second line of eq. `eq:legendre-rep`). -/
noncomputable def legendreTransform (g : Plane → EReal) (ξ : Plane) : EReal :=
  ⨆ x : Plane, ((ξ 0 * x 0 + ξ 1 * x 1 : ℝ) : EReal) - g x

/-- **Lemma 6.1** (`lemma:legendre-convex`, proof
"left to the interested reader"): the function `h` (`legendreH`) is convex, and its Legendre transform is
`h*(c,d) = 0` if `(c,d) ∈ (-∞,0]²` and `|cd| ≥ 1/4`, `h*(c,d) = +∞` otherwise.

Convexity of the extended-real-valued `h` is convexity of its epigraph `{(x, t) ∈ ℝ² × ℝ | h(x) ≤ t}`
(Rockafellar, *Convex Analysis*, Section 4). -/
def Lemma61LegendreConvexStmt : Prop :=
  Convex ℝ {q : Plane × ℝ | legendreH q.1 ≤ (q.2 : EReal)} ∧
    ∀ ξ : Plane, legendreTransform legendreH ξ =
      if ξ 0 ≤ 0 ∧ ξ 1 ≤ 0 ∧ 1 / 4 ≤ |ξ 0 * ξ 1| then 0 else ⊤

/-! ## The `Q_p`-flattened norm and Pareto hull (Section 6.2) -/

namespace PlanarNorm

variable (φ : PlanarNorm)

/-- The **`Q_p`-flattened norm ball**: the parallelogram
`conv(v_p, w_p, -w_p, -v_p)`, with `w_p = φ.flatW p`, `v_p = φ.flatV p` (eq. `eq:normball-facets`). -/
def flattenedBall (p : Plane) : Set Plane :=
  convexHull ℝ {φ.flatV p, φ.flatW p, -φ.flatW p, -φ.flatV p}

/-- The **`Q_p`-flattened norm** `φ_{Q_p}`: "the norm with unit
ball the parallelogram `conv(v_p, w_p, -w_p, -v_p)`", i.e. the gauge (Minkowski functional)
`x ↦ inf {r > 0 | x ∈ r · conv(v_p, w_p, -w_p, -v_p)}` of `PlanarNorm.flattenedBall`.

No junk value is hit for `p ∈ 𝒩*`: then `(w_p, v_p)` is a basis with `w_p × v_p > 0`
(`PlanarNorm.isFlatConeBasis_flatW_flatV`), so the parallelogram is a neighborhood of `0` and the infimum is over a
nonempty set bounded below by `0`; it is the norm `a w_p + b v_p ↦ |a| + |b|`. (For `p ∉ 𝒩*` it is not used.) -/
noncomputable def flattenedNorm (p : Plane) (x : Plane) : ℝ :=
  gauge (φ.flattenedBall p) x

/-- The **`Q_p`-flattened Pareto hull** (eq. `eq:flattened-hull`):
`𝒫_{Q_p}(A) = {x ∈ ℝ² | ∀ y ≠ x, ∃ a ∈ A, φ_{Q_p}(a - x) < φ_{Q_p}(a - y)}`, the Pareto hull (`paretoHull`) for
the flattened norm `φ_{Q_p}` (`PlanarNorm.flattenedNorm`), taken verbatim for every `A`. -/
def flattenedParetoHull (p : Plane) (A : Set Plane) : Set Plane :=
  {x | ∀ y, y ≠ x → ∃ a ∈ A, φ.flattenedNorm p (a - x) < φ.flattenedNorm p (a - y)}

end PlanarNorm

/-! ## Forcing a peeling direction (Section 6.2) -/

/-- **Lemma 6.2** (`lemma:cone-reduction`,
via Corollary 2.1 and Theorem 2.1): let `A ⊆ ℝ²` be finite.
(i) For all `p ∈ 𝒩*` and `x`, `x ∈ int(𝒫_{Q_p}(A))` implies `x ∈ int(𝒫(A))`.
(ii) For `x ∈ ℝ²` and `p ∈ 𝒩*`, if there are `y_1^±, y_2^± ∈ ℝ²` with (eq. `eq:polyhedral_cone_condition`)
`y_1^± ∈ (x ± int(Q_p)) ∩ A` and `y_2^± ∈ (x ± int(𝒬_p)) ∩ A`, then `x ∈ int(𝒫(A))`.

The set `A` of (ii) is the finite set fixed in (i) (the proof of (ii) applies (i) to it). `Q_p` is
`PlanarNorm.flatCone`, `𝒬_p` is `PlanarNorm.facetCone`, `𝒫` is `paretoHull`. -/
def Lemma62ConeReductionStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite →
    (∀ p ∈ φ.cornerSet, ∀ x : Plane,
      x ∈ interior (φ.flattenedParetoHull p A) → x ∈ interior (paretoHull φ A)) ∧
    (∀ x : Plane, ∀ p ∈ φ.cornerSet,
      (∃ y₁p y₁m y₂p y₂m : Plane,
        y₁p ∈ (x +ᵥ interior (φ.flatCone p)) ∩ A ∧ y₁m ∈ (x +ᵥ -interior (φ.flatCone p)) ∩ A ∧
        y₂p ∈ (x +ᵥ interior (φ.facetCone p)) ∩ A ∧ y₂m ∈ (x +ᵥ -interior (φ.facetCone p)) ∩ A) →
      x ∈ interior (paretoHull φ A))

/-- **Lemma 6.3** (`lemma:force-peel`,
via Lemma 6.2 and Proposition 2.1), **as printed**: let `A ⊆ ℝ²` be finite, `x ∈ ℝ²`, `p ∈ 𝒩*` with
`Q_p = [0,∞)²`, `u_A` the height function (eq. `eq:height`), and `R_z = [z, x]` for `z ≤ x`. If there are points
`y_1 ∈ ⋂_{z' ∈ R_z} (z' + int(Q_p))` and `y_2^± ∈ ⋂_{z' ∈ R_z} (z' ± int(𝒬_p))` with (eq.
`eq:cone-peeling-upper-bound`) `min(u_A(y_1), u_A(y_2^±)) ≥ u_A(x) + 1`, then `u_A(z) + ℓ(R_z ∩ A) ≤ u_A(x)`.

`u_A` is `height` and `ℓ` is `longestChain` (component-wise order), both `ℕ∞`-valued; `R_z` is
`rect z x`, `z ≤ x` is `CompLE z x`, `[0,∞)²` is `nonnegQuadrant`.

**This statement is false**: for `x ∈ A` and `z = x` the conclusion is `u_A(x) + 1 ≤ u_A(x)`, and the hypotheses
are satisfiable with `x ∈ A` (explicit `ℓ¹` example in the module docstring). See
`Lemma63ForcePeelCorrectedStmt`. -/
def Lemma63ForcePeelStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ x : Plane, ∀ p ∈ φ.cornerSet,
    φ.flatCone p = nonnegQuadrant → ∀ z : Plane, CompLE z x →
      (∃ y₁ y₂p y₂m : Plane,
        y₁ ∈ ⋂ z' ∈ rect z x, z' +ᵥ interior (φ.flatCone p) ∧
        y₂p ∈ ⋂ z' ∈ rect z x, z' +ᵥ interior (φ.facetCone p) ∧
        y₂m ∈ ⋂ z' ∈ rect z x, z' +ᵥ -interior (φ.facetCone p) ∧
        height φ A x + 1 ≤ min (height φ A y₁) (min (height φ A y₂p) (height φ A y₂m))) →
      height φ A z + longestChain (rect z x ∩ A) ≤ height φ A x

/-- Evidence for the failure of `Lemma63ForcePeelStmt`: if `x ∈ A` and `u_A(x) < ∞` (true for finite `A`), then
the printed conclusion at `z = x` fails, since `x` is a one-point chain in `R_x ∩ A`. Hence `Lemma63ForcePeelStmt`
forces the hypotheses of the lemma to be unsatisfiable whenever `z = x ∈ A`, which the `ℓ¹` example of the module
docstring contradicts. -/
theorem not_lemma63_conclusion_of_mem {φ : PlanarNorm} {A : Set Plane} {x : Plane} (hx : x ∈ A)
    (hfin : height φ A x ≠ ⊤) : ¬ height φ A x + longestChain (rect x x ∩ A) ≤ height φ A x := by
  have h1 : 1 ≤ longestChain (rect x x ∩ A) := by
    have hsub : ({x} : Set Plane) ⊆ rect x x ∩ A := by
      simp [rect, hx]
    unfold longestChain
    refine le_trans ?_ (le_iSup_of_le {x} (le_iSup_of_le hsub
      (le_iSup_of_le (Set.subsingleton_singleton.isChain) le_rfl)))
    simp
  intro h
  have h2 : height φ A x + 1 ≤ height φ A x := le_trans (add_le_add_right h1 _) h
  exact lt_irrefl _ ((ENat.add_one_le_iff hfin).1 h2)

/-- **Lemma 6.3, corrected** (`lemma:force-peel`): the hypotheses
of `Lemma63ForcePeelStmt`, with the conclusion `u_A(z) + ℓ^{int Q_p}(int(R_z) ∩ A) ≤ u_A(x)`, where
`ℓ^{int Q_p}` is the length of a longest chain for the strict component-wise order `y - x ∈ (0,∞)²`
(`qLongestChain (interior nonnegQuadrant)` with the open cone `int(Q_p)`) and `int(R_z)` is the open
rectangle.

This is what the proof shows: for a strict chain `z < x_1 < ⋯ < x_n < x` in `int(R_z) ∩ A`, the
dynamic programming principle (Proposition 2.1) gives `u_A(x_1) ≥ min(u_A(z), u_A(x) + 1)` and
`u_A(x_{i+1}) ≥ min(u_A(x_i) + 1, u_A(x) + 1)` (`x_i ∈ A ∩ (x_{i+1} - int(Q_p))`), the other cones being served by
`y_1, y_2^±` as in the proof of Lemma 6.2(i); for `n = 0` lower semicontinuity of `u_A` gives `u_A(z) ≤ u_A(x)`. -/
def Lemma63ForcePeelCorrectedStmt : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ x : Plane, ∀ p ∈ φ.cornerSet,
    φ.flatCone p = nonnegQuadrant → ∀ z : Plane, CompLE z x →
      (∃ y₁ y₂p y₂m : Plane,
        y₁ ∈ ⋂ z' ∈ rect z x, z' +ᵥ interior (φ.flatCone p) ∧
        y₂p ∈ ⋂ z' ∈ rect z x, z' +ᵥ interior (φ.facetCone p) ∧
        y₂m ∈ ⋂ z' ∈ rect z x, z' +ᵥ -interior (φ.facetCone p) ∧
        height φ A x + 1 ≤ min (height φ A y₁) (min (height φ A y₂p) (height φ A y₂m))) →
      height φ A z + qLongestChain (interior nonnegQuadrant) (interior (rect z x) ∩ A) ≤ height φ A x

end ParetoPeeling
