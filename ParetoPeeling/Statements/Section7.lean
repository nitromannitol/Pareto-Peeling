import ParetoPeeling.Defs.Pareto
import ParetoPeeling.Defs.Poisson
import ParetoPeeling.Defs.Section7
import ParetoPeeling.Defs.Viscosity

/-!
# Section 7: gradient control (statements)

Statements of the numbered results of Section 7 of the paper that are not in
`ParetoPeeling.Statements.Section7Cones`, one `def <Name>Stmt : Prop` each, with their printed
numbers:
* `Prop71DegenerateDirectionsStmt` — Proposition 7.1 (`prop:degenerate-directions`);
* `Lemma71DualOneStmt` — Lemma 7.1 (`lemma:degenerate-directions-dual-1`);
* `Lemma72DualTwoStmt` — Lemma 7.2 (`lemma:degenerate-directions-dual-2`), as printed;
* `Lemma72DualTwoExistsStmt` — the form of Lemma 7.2 that the reduction of Proposition 7.1 needs (not printed);
* `Lemma73NonzeroStmt` — Lemma 7.3 (`lemma:degenerate-directions-nonzero`);
* `Lemma74BoxGrowthStmt` — Lemma 7.4 (`lemma:box-growth`);
* `Prop72LLNStmt` — Proposition 7.2 (`prop:LLN`);
* `Lemma75UnidirectionalGrowthStmt` — Lemma 7.5 (`lemma:unidirectional-growth`);
* `Lemma76ReducedPlanarGrowthStmt` — Lemma 7.6 (`lemma:reduced-planar-growth`);
* `Prop73SpecialParetoStmt` — Proposition 7.3 (`prop:special-pareto`);
* `Lemma77SpecialPlanarGrowthStmt` — Lemma 7.7 (`lemma:special-planar-growth`).

Definitions introduced here: `rationalPoints` (`ℚ²`), `IsCube` (the cubes of Proposition 7.2), `upperRightQuadrant` (the quadrant
`[0, ∞)²` of the hypothesis "`Q_p = [0, ∞)²`" of Lemmas 7.4 and 7.5) and `PlanarNorm.IsSpecialParetoChoice` (the
property of the functions `ζ, R̄` of Proposition 7.3, used by Lemma 7.7).

**The random setting** is that of `ParetoPeeling.Statements.Section4`: an *arbitrary* sequence `X : ℕ → Ω → Set Plane`
on one probability space `(Ω, P)`, each `X n` an `IsPoissonPointProcess` of mean measure `poissonIntensity U (n f)`
(the paper never specifies the joint law of `(X_{nf})_n`).
`u_n = heightReal φ (X n ω)` (the unscaled height, used by Lemmas 7.4, 7.5, 7.7) and `u_* = lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)`
(eq. `eq:lower-half-relaxed`, `EReal`-valued, used by Proposition 7.1 and Lemmas 7.1-7.3, 7.6). The junk value
`⊤.toNat = 0` of `heightReal` is a.s. not hit (`X n ω` is a.s. finite, `u_n ≤ #X_n`). The standing hypotheses on `U`
("bounded, open") and on `f` (`IsAdmissibleDensity`) are stated in every random statement.

**The main assumption.** Proposition 7.1 and Lemmas 7.1-7.3 complete the proof of Proposition 4.4, whose
hypothesis is the main assumption eq. `eq:linear-assumption` (`PlanarNorm.HasBoundaryFacet`), and their proofs
use a `p ∈ 𝒩*` (`𝒩* ≠ ∅` is eq. `eq:facets_characterize`); they are stated under it. (For a strictly
convex ball `𝒩* = ∅`, `H̄_φ ≡ 0` and the supremum of Lemma 7.2 is `-∞`.) Lemmas 7.4 and 7.5 assume instead `p ∈ 𝒩*`
with `Q_p = [0, ∞)²`; Lemmas 7.6, 7.7 and Proposition 7.3 do not assume it (they are vacuous when `ℰ̃ = ∅`).

**The functions `ρ : (0, ∞) → (0, ∞)`** (Lemmas 7.4-7.7) are written `ρ : ℝ → ℝ` positive on `(0, ∞)`. The paper
evaluates them at `f(x₀)` only, so they are chosen after the deterministic geometric data (`φ`, `p`, `ζ`, `R̄`, `𝒟`)
and before `U`, `f`, the probability space and `X` (the proof of Lemma 7.4 gives
`ρ(γ) = c (1 - exp(-C γ))⁴` with universal `c, C`). Likewise `ζ` in Lemma 7.6 and `ζ, R̄` in Proposition 7.3 are
functions on `ℰ̃` (written `Plane → ℝ`, positive on `ℰ̃`) chosen after `φ` only.

**The super-level set `{f > f(x₀)/2}`** (Lemmas 7.4-7.7): `f` is a function on `U`, so the set is
`{x ∈ U | f(x) > f(x₀)/2}`; the Lean `f : Plane → ℝ` is arbitrary outside `U`, where `X_{nf}` has no points, so the
intersection with `U` is written out. Every box `x₀ + ...` in these hypotheses contains `x₀`, so `x₀ ∈ U` and
`f(x₀) > 0` there, and `ρ` is evaluated in `(0, ∞)`.

**Minima** `s = min {u(z) | z ∈ x₀ + D}` over a box `D` (Lemmas 7.5-7.7): for `u_n` (real) it is
`sInf (u_n '' (x₀ +ᵥ D))`, a true infimum (the image is nonempty and bounded below by `0`; it is attained as `u_n` is
`ℕ`-valued); the real `⨅ z ∈ S` is avoided because its empty inner infima are the junk value `0`. For `u_*`
(`EReal`) it is the `EReal` infimum `⨅ z ∈ x₀ +ᵥ D, u_* z` (attained, `u_*` being lower semicontinuous on `U`).

**Balls.** `B(q, R)` is `Metric.closedBall q R` (convention of `ParetoPeeling.Defs.Plane`). `ParetoPeeling.Statements.Section7Cones`
writes `Metric.ball` for the balls of Proposition 7.5 and Lemma 7.8; for the existential radii there the two readings
are equivalent (shrink the radius).

**Translates.** `x₀ + S` is `x₀ +ᵥ S` and `x - S` is `x +ᵥ -S` (pointwise operations on `Set Plane`); `x - A ∩ B`
 is `x - (A ∩ B)`. `[-a, a]²` and `[-a, 0] × [-b, b]` are `rect`s.

**Reported issues (statements written as printed).**
* Proposition 7.1, reduction: (i)-(iii) imply `H̄_φ(Dψ(x₀)) > 0` only if the supremum in (ii) is
  attained. When `𝒩*` is infinite, `sup_{p ∈ 𝒩*} ⟨Dψ, v_p⟩⟨Dψ, w_p⟩ ≥ 0` (Lemma 7.2 as printed) is compatible with
  every term being negative, and then Lemma 7.1 does not apply. The proof of Lemma 7.2 argues from
  the negation "`⟨Dψ, v_p⟩⟨Dψ, w_p⟩ < 0` for all `p`" via eq. `eq:gradient-part` (the "equivalence"
  holds in this direction), so it gives `Lemma72DualTwoExistsStmt`, which is what the reduction needs.
* Proposition 7.2 (proof): `R = x₀ + [-2⁻¹n^{1/2}, 2⁻¹n^{1/2}]²` should have side `n^{-1/2}`, as in the
  statement. The statement is unaffected.
* Lemmas 7.4, 7.5, 7.7: the "strong law of large numbers" is applied to a triangular array (the Bernoulli
  variables change with `n`), so it does not apply as such to an arbitrary coupling; a Chernoff bound
  `P(Bin(m, p) < mp/2) ≤ exp(-cm)` with `m ≍ a√n` is summable in `n`, and Borel-Cantelli gives the a.s. statement for
  every coupling. The a.s. event must be indexed by `(x₀, a)`, not `x₀` alone.
* Lemma 7.1 (proof) and Lemma 7.3 (sketch): the printed `ε²` step of Lemma 7.1 and
  the sign of `𝒬_p` in Lemma 7.3 need repair; the statements are unaffected.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace Pointwise

namespace ParetoPeeling

universe u

/-! ## Definitions used by the statements -/

/-- The quadrant `[0, ∞)² = {x ∈ ℝ² | x₁ ≥ 0, x₂ ≥ 0}` of the hypothesis "`Q_p = [0, ∞)²`" of Lemma 7.4
(`lemma:box-growth`) and Lemma 7.5 (`lemma:unidirectional-growth`).
-/
def upperRightQuadrant : Set Plane :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- The set `ℚ²` of points of `ℝ²` with rational coordinates (Lemmas 7.4, 7.5, 7.7).
-/
def rationalPoints : Set Plane :=
  {x | ∃ r₁ r₂ : ℚ, x = pt r₁ r₂}

/-- `R ⊆ ℝ²` is a cube (a closed axis-parallel square) of side length `ℓ` (Proposition 7.2, `prop:LLN`):
`R = c + [-ℓ/2, ℓ/2]²` for some `c ∈ ℝ²`, the form used in the proof. -/
def IsCube (R : Set Plane) (ℓ : ℝ) : Prop :=
  ∃ c : Plane, R = c +ᵥ rect (pt (-(ℓ / 2)) (-(ℓ / 2))) (pt (ℓ / 2) (ℓ / 2))

namespace PlanarNorm

/-- `(ζ, R̄)` have the property of the conclusion of Proposition 7.3 (`prop:special-pareto`):
for any `q ∈ ℰ̃`, if `q' ∈ B(q, R̄(q)) ∩ ℰ̃` and
`x^{+,+}, x^{-,+}, x^{+,-}, x^{-,-} ∈ ℝ²` satisfy
`x^{+,+} ∈ A_{ζ(q)}(q) ∩ int(Q_{+,+}(q'))`, `x^{-,+} ∈ A_{ζ(q)}(q) ∩ int(Q_{-,+}(q'))`,
`x^{+,-} ∈ int(Q_{+,-}(q'))`, `x^{-,-} ∈ int(Q_{-,-}(q'))` (eqs. `E: special-pareto-1`, `E: special-pareto-2`), then
`0 ∈ int(𝒫({x^{+,+}, x^{-,+}, x^{+,-}, x^{-,-}}))`.
Positivity of `ζ, R̄` on `ℰ̃` is not included; Proposition 7.3 asserts it separately. -/
def IsSpecialParetoChoice (φ : PlanarNorm) (ζ R : Plane → ℝ) : Prop :=
  ∀ q ∈ φ.offFacetExtremeSet, ∀ q' ∈ Metric.closedBall q (R q) ∩ φ.offFacetExtremeSet,
    ∀ xPP xMP xPM xMM : Plane,
      xPP ∈ conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q') →
      xMP ∈ conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q') →
      xPM ∈ interior (quadrantPlusMinus q') → xMM ∈ interior (quadrantMinusMinus q') →
        (0 : Plane) ∈ interior (paretoHull φ {xPP, xMP, xPM, xMM})

end PlanarNorm

/-! ## Proposition 7.1 and Lemmas 7.1-7.3: the gradient at a contact point -/

/-- **Proposition 7.1** (`prop:degenerate-directions`): on an event
of probability 1, if `x₀ ∈ U` and `ψ` is a smooth function touching `u_*` from below at `x₀`, then
`H̄_φ(Dψ(x₀)) > 0`.

Under the main assumption eq. `eq:linear-assumption` (see the module docstring). `H̄_φ` is the real-valued
`PlanarNorm.effHamiltonian`, as in Proposition 4.4; its junk value `⊤.toReal = 0` is never hit (`H̄_φ < ∞`,
Proposition 2.6), and if it were, the claim `> 0` would only be harder. Reported: the reduction to Lemmas 7.1-7.3
 needs `Lemma72DualTwoExistsStmt` (see the module docstring). -/
def Prop71DegenerateDirectionsStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
        TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
          0 < φ.effHamiltonian (gradient ψ x₀)

/-- **Lemma 7.1** (`lemma:degenerate-directions-dual-1`): on an
event of probability 1, if `x₀ ∈ U`, `p ∈ 𝒩*`, `ψ` is a smooth function touching `u_*` from below at `x₀`, and
`Dψ(x₀) ≠ 0`, then `⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ > 0` if `⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0`.

Under the main assumption eq. `eq:linear-assumption` (see the module docstring). `v_p, w_p` are
`PlanarNorm.flatV`, `PlanarNorm.flatW` (eq. `eq:normball-facets`); for `p ∈ 𝒩*` they are the true basis vectors
(`PlanarNorm.isFlatConeBasis_flatW_flatV`, `ParetoPeeling.Infra.NormGeometry`). -/
def Lemma71DualOneStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ U, ∀ p ∈ φ.cornerSet, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
        TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
          gradient ψ x₀ ≠ 0 →
            0 ≤ ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ →
              0 < ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ

/-- **Lemma 7.2** (`lemma:degenerate-directions-dual-2`),
**as printed**: on an event of probability 1, if `x₀ ∈ U`, `ψ` is a smooth function touching `u_*` from below at
`x₀`, and `Dψ(x₀) ≠ 0`, then `sup_{p ∈ 𝒩*} ⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0`.

Under the main assumption eq. `eq:linear-assumption` (see the module docstring). The supremum is taken in `EReal`,
so the real `sSup ∅ = 0` junk value is not used (for `𝒩* = ∅` the supremum is `⊥ = -∞`). Reported: this printed
form does not suffice for the reduction of Proposition 7.1 when `𝒩*` is infinite; see `Lemma72DualTwoExistsStmt`. -/
def Lemma72DualTwoStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
        TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
          gradient ψ x₀ ≠ 0 →
            (0 : EReal) ≤ ⨆ p ∈ φ.cornerSet,
              ((⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ : ℝ) : EReal)

/-- **Lemma 7.2, attained form** (not printed; it strengthens `Lemma72DualTwoStmt`): on an event of probability 1,
if `x₀ ∈ U`, `ψ` is a smooth function touching `u_*` from below at `x₀`, and `Dψ(x₀) ≠ 0`, then there is a
`p ∈ 𝒩*` with `⟨Dψ(x₀), v_p⟩⟨Dψ(x₀), w_p⟩ ≥ 0`.

This is what the reduction of Proposition 7.1 to Lemmas 7.1-7.3
uses, and what the proof of Lemma 7.2 (by contradiction from "`⟨Dψ, v_p⟩⟨Dψ, w_p⟩ < 0` for every
`p ∈ 𝒩*`", which gives eq. `eq:gradient-part`) proves. Under the main assumption eq. `eq:linear-assumption`. -/
def Lemma72DualTwoExistsStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
        TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
          gradient ψ x₀ ≠ 0 →
            ∃ p ∈ φ.cornerSet, 0 ≤ ⟪gradient ψ x₀, φ.flatV p⟫_ℝ * ⟪gradient ψ x₀, φ.flatW p⟫_ℝ

/-- **Lemma 7.3** (`lemma:degenerate-directions-nonzero`): on an
event of probability 1, if `x₀ ∈ U` and `ψ` is a smooth function touching `u_*` from below at `x₀`, then
`Dψ(x₀) ≠ 0`.

Under the main assumption eq. `eq:linear-assumption` (see the module docstring; the proof uses a
`p ∈ 𝒩*`). -/
def Lemma73NonzeroStmt : Prop :=
  ∀ (φ : PlanarNorm) (U : Set Plane) (f : Plane → ℝ), φ.HasBoundaryFacet → IsOpen U →
    Bornology.IsBounded U → IsAdmissibleDensity U f →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ U, ∀ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ x₀ →
        TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (X n ω)) x₀ →
          gradient ψ x₀ ≠ 0

/-! ## Box growth (Section 7.2) -/

/-- **Lemma 7.4** (`lemma:box-growth`): suppose `Q_p = [0, ∞)²`
for some `p ∈ 𝒩*`. There is a function `ρ : (0, ∞) → (0, ∞)` so that on an event of probability 1, if `x₀ ∈ ℚ²` and
`a ∈ ℚ ∩ (0, ∞)` are chosen so that `x₀ + [-a, a]² ⊆ {f > f(x₀)/2}`, and `y^{+,+}, y^{+,-}, y^{-,+}, y^{-,-} ∈ ℝ²`
satisfy
`y^{+,+} ∈ (x₀ + (a, a)) + int(Q_p)`, `y^{+,-} ∈ (x₀ + (a, -a)) - int(𝒬_p)`,
`y^{-,+} ∈ (x₀ + (-a, a)) + int(𝒬_p)`, `y^{-,-} ∈ (x₀ + (-a, -a)) - int(Q_p)`,
then for all `n` sufficiently large,
`u_n(x₀) ≥ min(u_n(y^{+,+}), u_n(y^{+,-}), u_n(y^{-,+}), u_n(y^{-,-})) + ρ(f(x₀)) a √n`.

`Q_p` and `𝒬_p` are `φ.flatCone p` and `φ.facetCone p`, as printed (with the orientation `w_p × v_p > 0`,
`Q_p = [0, ∞)²` forces `𝒬_p = (-∞, 0] × [0, ∞)`). `ℚ²` is `rationalPoints`;
`{f > f(x₀)/2}` is `{x ∈ U | f(x) > f(x₀)/2}` and `ρ` is chosen before `U, f` (module docstring). The threshold in
"for all `n` sufficiently large" may depend on the `y`'s, as printed. -/
def Lemma74BoxGrowthStmt : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, φ.flatCone p = upperRightQuadrant →
    ∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < ρ t) ∧
      ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, ∀ a : ℚ, 0 < a →
          x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
          ∀ yPP yPM yMP yMM : Plane,
            yPP ∈ (x₀ + pt a a) +ᵥ interior (φ.flatCone p) →
            yPM ∈ (x₀ + pt a (-a)) +ᵥ -interior (φ.facetCone p) →
            yMP ∈ (x₀ + pt (-a) a) +ᵥ interior (φ.facetCone p) →
            yMM ∈ (x₀ + pt (-a) (-a)) +ᵥ -interior (φ.flatCone p) →
            ∀ᶠ n : ℕ in atTop,
              min (min (heightReal φ (X n ω) yPP) (heightReal φ (X n ω) yPM))
                  (min (heightReal φ (X n ω) yMP) (heightReal φ (X n ω) yMM)) +
                  ρ (f x₀) * a * Real.sqrt n ≤
                heightReal φ (X n ω) x₀

/-- **Proposition 7.2** (`prop:LLN`): fix `n ∈ ℕ`, `γ > 0`, and
`f ∈ L^∞_loc(ℝ²)`, and let `X_{nf}` be a Poisson process in `ℝ²` of intensity `nf`. If `R ⊆ ℝ²` is a cube of side
length `n^{-1/2}` such that `f(x) ≥ γ` for each `x ∈ R`, then there is another cube `R' ⊆ R` such that the random
variable `1{X_{nf} ∩ R' ≠ ∅}` is `Bernoulli(p')` with `p' = 1 - exp(-γ)`.

Formalization: `n ≥ 1` (the paper's `ℕ`; for `n = 0`, `0^{-1/2} = 0` in Lean and the claim is false).
`f ∈ L^∞_loc(ℝ²)` is "`f ∈ L^∞(K)` for every compact `K`". The intensity is `poissonIntensity univ (n f)`
(`ENNReal.ofReal` clips negative values of `f`, which an intensity cannot have; on `R`, `f ≥ γ > 0`). The cube `R'`
(of positive side) is chosen before the process, as in the proof (intermediate value theorem): the law of
`1{X_{nf} ∩ R' ≠ ∅}` depends only on the intensity. "`Bernoulli(p')`" for an indicator is: the event is measurable and
has probability `p'`. Reported: the proof writes the side of `R` as `n^{1/2}`. -/
def Prop72LLNStmt : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ γ : ℝ, 0 < γ → ∀ f : Plane → ℝ,
    (∀ K : Set Plane, IsCompact K → MemLp f ⊤ (volume.restrict K)) →
    ∀ R : Set Plane, IsCube R ((n : ℝ) ^ (-(1 / 2 : ℝ))) → (∀ x ∈ R, γ ≤ f x) →
      ∃ R' : Set Plane, (∃ ℓ : ℝ, 0 < ℓ ∧ IsCube R' ℓ) ∧ R' ⊆ R ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Set Plane),
          IsPoissonPointProcess P X (poissonIntensity Set.univ fun x => (n : ℝ) * f x) →
            MeasurableSet {ω | X ω ∩ R' ≠ ∅} ∧
              P {ω | X ω ∩ R' ≠ ∅} = ENNReal.ofReal (1 - Real.exp (-γ))

/-! ## Planar growth (Section 7.3) -/

/-- **Lemma 7.5** (`lemma:unidirectional-growth`): suppose
`Q_p = [0, ∞)²` for `p ∈ 𝒩*`. There is a function `ρ : (0, ∞) → (0, ∞)` so that on an event of probability 1, if
`x₀ ∈ ℚ²` and `a, b ∈ ℚ ∩ (0, ∞)` are chosen so that `x₀ + [-a, 0] × [-b, b] ⊆ {f > f(x₀)/2}`, `y^{+,+}` and
`y^{+,-}` are any two points in `ℝ²` satisfying `y^{+,+} ∈ x₀ + (0, b) + int(Q_p)` and
`y^{+,-} ∈ x₀ + (0, -b) - int(𝒬_p)`, and `s := min {u_n(z) | z ∈ x₀ + [-a, 0] × [-b, b]}`, then for all `n`
sufficiently large (eq. `eq:growth-estimate-result1`)
`u_n(x₀) ≥ min {u_n(y^{+,+}), u_n(y^{+,-}), s + ρ(f(x₀)) √(abn)}`.

Conventions as in `Lemma74BoxGrowthStmt`; `s = s_n` depends on `n` and is the true infimum
`sInf (u_n '' (x₀ + [-a, 0] × [-b, b]))` (module docstring). -/
def Lemma75UnidirectionalGrowthStmt : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, φ.flatCone p = upperRightQuadrant →
    ∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < ρ t) ∧
      ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, ∀ a b : ℚ, 0 < a → 0 < b →
          x₀ +ᵥ rect (pt (-a) (-b)) (pt 0 b) ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
          ∀ yPP yPM : Plane,
            yPP ∈ (x₀ + pt 0 b) +ᵥ interior (φ.flatCone p) →
            yPM ∈ (x₀ + pt 0 (-b)) +ᵥ -interior (φ.facetCone p) →
            ∀ᶠ n : ℕ in atTop,
              min (min (heightReal φ (X n ω) yPP) (heightReal φ (X n ω) yPM))
                  (sInf (heightReal φ (X n ω) '' (x₀ +ᵥ rect (pt (-a) (-b)) (pt 0 b))) +
                    ρ (f x₀) * Real.sqrt (a * b * n)) ≤
                heightReal φ (X n ω) x₀

/-! ## Toward Lemma 7.2: reduced planar growth and special Pareto hulls (Section 7.6) -/

/-- **Lemma 7.6** (`lemma:reduced-planar-growth`): there are
functions `ζ : ℰ̃ → (0, ∞)` and `ρ : (0, ∞) → (0, ∞)` such that, on an event of probability one, if for some
`q ∈ ℰ̃`, `x^{-,+}, x₀, x^{+,+} ∈ U`, and `a, b > 0`, we have
`x₀ + D^q_-[a, b] ⊆ {f > f(x₀)/2}`, `x₀ + D^q_-[a, b] ⊆ x^{+,+} - A_{ζ(q)}(q) ∩ int(Q_{+,+}(q))`,
`x₀ + D^q_-[a, b] ⊆ x^{-,+} - A_{ζ(q)}(q) ∩ int(Q_{-,+}(q))`, and `s := min {u_*(x) | x ∈ x₀ + D^q_-[a, b]}`, then
`u_*(x₀) ≥ min {u_*(x^{-,+}), u_*(x^{+,+}), s + ρ(f(x₀)) √(2ab)}`.

`u_*` is the `EReal`-valued `lowerHalfRelaxedLimit`, `s` its `EReal` infimum over the rectangle, and `a, b` are real,
as printed. `D^q_-[a, b]` is `lowerRect q a b`; `q ∈ ℰ̃` is an extreme point of the symmetric ball `{φ ≤ 1}`, hence
`q ≠ 0` (`0 = (x + (-x))/2`), so the junk case `q = 0` of `lowerRect` is not hit. -/
def Lemma76ReducedPlanarGrowthStmt : Prop :=
  ∀ φ : PlanarNorm, ∃ ζ : Plane → ℝ, (∀ q ∈ φ.offFacetExtremeSet, 0 < ζ q) ∧
    ∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < ρ t) ∧
      ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, ∀ q ∈ φ.offFacetExtremeSet, ∀ xMP ∈ U, ∀ x₀ ∈ U, ∀ xPP ∈ U, ∀ a b : ℝ, 0 < a → 0 < b →
          x₀ +ᵥ lowerRect q a b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} →
          x₀ +ᵥ lowerRect q a b ⊆ xPP +ᵥ -(conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q)) →
          x₀ +ᵥ lowerRect q a b ⊆ xMP +ᵥ -(conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q)) →
            min (min (lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) xMP)
                  (lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) xPP))
                ((⨅ x ∈ x₀ +ᵥ lowerRect q a b,
                    lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) x) +
                  ((ρ (f x₀) * Real.sqrt (2 * a * b) : ℝ) : EReal)) ≤
              lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (X n ω)) x₀

/-- **Proposition 7.3** (`prop:special-pareto`): there are
functions `ζ, R̄ : ℰ̃ → (0, ∞)` with the following property: for any `q ∈ ℰ̃`, if `q' ∈ B(q, R̄(q)) ∩ ℰ̃` and
`x^{+,+}, x^{-,+}, x^{+,-}, x^{-,-} ∈ ℝ²` are such that `x^{+,+} ∈ A_{ζ(q)}(q) ∩ int(Q_{+,+}(q'))`,
`x^{-,+} ∈ A_{ζ(q)}(q) ∩ int(Q_{-,+}(q'))`, `x^{+,-} ∈ int(Q_{+,-}(q'))`, `x^{-,-} ∈ int(Q_{-,-}(q'))`, then
`0 ∈ int(𝒫({x^{+,+}, x^{-,+}, x^{+,-}, x^{-,-}}))` (`PlanarNorm.IsSpecialParetoChoice`). Deterministic;
`ζ, R̄` depend on `φ` only. -/
def Prop73SpecialParetoStmt : Prop :=
  ∀ φ : PlanarNorm, ∃ ζ R : Plane → ℝ, (∀ q ∈ φ.offFacetExtremeSet, 0 < ζ q ∧ 0 < R q) ∧
    φ.IsSpecialParetoChoice ζ R

/-- **Lemma 7.7** (`lemma:special-planar-growth`): let
`ζ, R̄ : ℰ̃ → (0, ∞)` be the functions from Proposition 7.3. There is a function `ρ : (0, ∞) → (0, ∞)` such that, on
an event of probability 1, if `q ∈ ℰ̃`, `q' ∈ 𝒟` (eq. `eq:dense-set-approximation`), `x₀ ∈ ℚ²`, and
`a, b ∈ ℚ ∩ (0, ∞)` are chosen so that `x₀ + D^{q'}_-[a, b] ⊆ {f > f(x₀)/2}`, `q' ∈ B(q, R̄(q))`;
`x^{+,+}, x^{-,+} ∈ ℝ²` are points such that `x₀ + D^{q'}_-[a, b] ⊆ x^{-,+} - A_{ζ(q)}(q) ∩ int(Q_{-,+}(q'))`,
`x₀ + D^{q'}_-[a, b] ⊆ x^{+,+} - A_{ζ(q)}(q) ∩ int(Q_{+,+}(q'))`; and
`s_n := min {u_n(z) | z ∈ x₀ + D^{q'}_-[a, b]}`, then for all `n` sufficiently large
(eq. `eq:growth-estimate-result2`) `u_n(x₀) ≥ min {u_n(x^{+,+}), u_n(x^{-,+}), s_n + ρ(f(x₀)) √(2abn)}`.

"The functions from Proposition 7.3" is rendered as the hypothesis that `ζ, R̄` are positive on `ℰ̃` and satisfy
`PlanarNorm.IsSpecialParetoChoice`; the statement is required for every such pair, which covers the paper's choice.
`𝒟` is any countable dense subset of `ℰ̃` (`𝒟 ⊆ ℰ̃`, `𝒟` countable, `ℰ̃ ⊆ closure 𝒟`), fixed before
`ρ`. `q' ∈ 𝒟 ⊆ ℰ̃` gives `q' ≠ 0` (see `Lemma76ReducedPlanarGrowthStmt`). Other conventions as in
`Lemma74BoxGrowthStmt` and `Lemma75UnidirectionalGrowthStmt`. -/
def Lemma77SpecialPlanarGrowthStmt : Prop :=
  ∀ φ : PlanarNorm, ∀ ζ R : Plane → ℝ, (∀ q ∈ φ.offFacetExtremeSet, 0 < ζ q ∧ 0 < R q) →
    φ.IsSpecialParetoChoice ζ R →
    ∀ 𝒟 : Set Plane, 𝒟 ⊆ φ.offFacetExtremeSet → 𝒟.Countable → φ.offFacetExtremeSet ⊆ closure 𝒟 →
    ∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < ρ t) ∧
      ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → Bornology.IsBounded U → IsAdmissibleDensity U f →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
        (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity U fun x => (n : ℝ) * f x)) →
        ∀ᵐ ω ∂P, ∀ q ∈ φ.offFacetExtremeSet, ∀ q' ∈ 𝒟, ∀ x₀ ∈ rationalPoints, ∀ a b : ℚ, 0 < a → 0 < b →
          x₀ +ᵥ lowerRect q' a b ⊆ {x | x ∈ U ∧ f x₀ / 2 < f x} → q' ∈ Metric.closedBall q (R q) →
          ∀ xPP xMP : Plane,
            x₀ +ᵥ lowerRect q' a b ⊆ xMP +ᵥ -(conicNbhd (ζ q) q ∩ interior (quadrantMinusPlus q')) →
            x₀ +ᵥ lowerRect q' a b ⊆ xPP +ᵥ -(conicNbhd (ζ q) q ∩ interior (quadrantPlusPlus q')) →
            ∀ᶠ n : ℕ in atTop,
              min (min (heightReal φ (X n ω) xPP) (heightReal φ (X n ω) xMP))
                  (sInf (heightReal φ (X n ω) '' (x₀ +ᵥ lowerRect q' a b)) +
                    ρ (f x₀) * Real.sqrt (2 * a * b * n)) ≤
                heightReal φ (X n ω) x₀

end ParetoPeeling
