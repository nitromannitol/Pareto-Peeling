import ParetoPeeling.Statements.Section6
import ParetoPeeling.Steps.Sec3.Prop31
import ParetoPeeling.Steps.Sec4.Lemma43
import ParetoPeeling.Infra.HalfRelaxed
import ParetoPeeling.Infra.NormGeometry
import ParetoPeeling.Infra.ParetoHull

/-! # Proposition 6.1 (conditional supersolution property): reduction to steps

Proposition 6.1 (`Prop61ConditionalSupersolutionStmt`, `prop:conditional-supersolution`,
proof in Section 6.3).

**The argument.** Fix `ω` in the event of probability one, `x₀ ∈ U` and a smooth `ψ` touching the lower half-relaxed
limit `u_*` from below at `x₀` with `H̄_φ(Dψ(x₀)) > 0`. Put `ξ = Dψ(x₀)`. There is `p ∈ 𝒩*` with
`a = ⟨ξ, w_p⟩ > 0`, `b = ⟨ξ, v_p⟩ > 0` and `ab / (w_p × v_p) ≤ H̄_φ(ξ)` (`Prop61CornerChoiceStep`: in the
coordinates `L = L_{Q_p}`, `Q_p = [0, ∞)²` and `ψ_{x_1}, ψ_{x_2} > 0`). Suppose `ab < J f(x₀)`, `J = w_p × v_p`, and
fix `m ∈ (ab, J f(x₀))`. With `d = b w_p + a v_p` (the direction `(a, b) ↦ (ψ_{x_2}, ψ_{x_1})` of
eq. `eq:test-function-lower-bound-2` in the coordinates of `L`), for every small `ζ > 0`:
* the points `y_1 ∈ x₀ + int(Q_p)`, `y_2^± ∈ x₀ ± int(𝒬_p)` of eq. `eq:lower-bound-super-solution-proof1`
  (`Prop61ConePointsStep`, `Prop61AscentStep`) force `u_n(y) ≥ u_n(x) + 1` at every `x` where
  `ū_n(x)` is close to `u_*(x₀)` (eq. `eq:need-this-to-force-peels`, `Prop61NeedThisToForcePeelsStep`);
* Lemma 6.3 (corrected), in the coordinates of `Q_p` (`Prop61ForcePeelStep`), gives
  `u_n(x - ζd) + ℓ^{int Q_p}(int R ∩ X_{nf}) ≤ u_n(x)` on the parallelogram `R = (x - ζd + Q_p) ∩ (x - Q_p)`;
* a fixed coordinate rectangle `B' ⊆ L(int R)` (`Prop61BoxStep`, eq. `eq:strict-inclusion`) and the absence of ties
  (`Prop61StrictChainStep`) bound the chain length below by `ℓ(L(X_{nf}) ∩ B')`, whose `liminf` is at least
  `2 (m |B'|)^{1/2} = κζ`, `κ = 2(1 - 2s)(mab)^{1/2}` (Proposition 3.1 for the image process, of intensity `n g` with
  `g(L x) = J f(x)`, `Prop61ImageIntensityStep`);
* the half-relaxed limit turns this into `u_*(x₀ - ζd) + κζ ≤ u_*(x₀)` (`Prop61HalfRelaxedTransferStep`,
  eq. `eq:height-function-lower-bound`), hence `ψ(x₀ - ζd) + κζ ≤ ψ(x₀)` (eq. `eq:test-function-lower-bound`).
Then `κ ≤ ⟨ξ, d⟩ = 2ab` (`Prop61SlopeStep`), while the margin `s` was chosen with `κ > 2ab`.

**Deviations from the printed proof.**
* No change of variables of the norm: Corollary 2.3 is not used. The linear map `L = L_{Q_p}` (eq. `eq:q-linear-map`)
  acts only on the point process (mapping theorem, `IsPoissonPointProcess.image`) and on the chains, and Lemma 6.3
  is proved directly for a general flat cone `Q_p` (`Prop61ForcePeelStep`), from the same two ingredients as
  `lemma63Corrected` (the dynamic programming principle in four cones and lower semicontinuity of `u_A`). The image
  intensity is `n g` with `g = J 1_{L(U)} f ∘ L^{-1}` (the paper's `n f |v_p × w_p|`).
* The Legendre transform (Lemma 6.1) is not needed: eq. `eq:test-function-lower-bound-2` is used at
  the single point `(a, b) = (ψ_{x_2}(x₀), ψ_{x_1}(x₀))`, the maximiser in the computation of `h*`, where it reads
  `2 ψ_{x_1} ψ_{x_2} ≥ 2 (f(x₀) J ψ_{x_1} ψ_{x_2})^{1/2}`. The limits `ζ → 0⁺` and `inf f → f(x₀)` are replaced by
  an argument by contradiction with the margins `m` and `s`.
* The printed "`x₀ - ζz`" should read `x₀ + ζz` (the rectangle is
  `x₀^{(n)} + [ζz, 0]`, `z ≤ 0`); here the lower corner is `x - ζd`.
* The sequence `x₀^{(n)}` realising `u_*(x₀)` exists only along a subsequence; instead,
  `Prop61HalfRelaxedTransferStep` works with the relaxed infima of eq. `eq:lower-half-relaxed` directly.
* The rectangle `R_ζ^{(n)}` moves with `x₀^{(n)}`; Proposition 3.1 is applied to a fixed rectangle
  `B'` contained in all of them (`Prop61BoxStep`), with `liminf` in place of the printed `lim`.
* Lemma 6.3 (corrected) counts strict chains in the open parallelogram; `ℓ(L(X_{nf}) ∩ B')` is a lower bound because
  a.s. no two points of `L(X_{nf})` share a coordinate (`Prop31NoTiesStep`).
* The event of probability one is the intersection, over the countably many `p ∈ 𝒩*`
  (`PlanarNorm.countable_cornerSet`), of the events of Proposition 3.1 and of `Prop31NoTiesStep` for the image
  processes `L_{Q_p}(X_{nf})`, with the a.s. finiteness of the `X_{nf}`; it does not depend on `x₀` or `ψ`.
* The strict local minimum is not used.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal InnerProductSpace Pointwise

namespace ParetoPeeling

universe u

/-! ## The steps -/

/-- **Step of Proposition 6.1** ("By Corollary 2.3 and
eq. `eq:supersolution-gradient-assumption`, we may make a change of variables so that there is `p ∈ 𝒩*` with
`Q_p = [0, ∞)²` and `min(ψ_{x_1}(x₀), ψ_{x_2}(x₀)) > 0`"), in the coordinates of `ℝ²`: if `H̄_φ(ξ) > 0`, there is
`p ∈ 𝒩*` with `⟨ξ, w_p⟩ > 0`, `⟨ξ, v_p⟩ > 0` (the partial derivatives in the coordinates of `L_{Q_p}`) and
`⟨ξ, w_p⟩⟨ξ, v_p⟩ / (w_p × v_p) ≤ H̄_φ(ξ)` (the `p`-term of eq. `eq:effective-hamiltonian`). -/
def Prop61CornerChoiceStep : Prop :=
  ∀ (φ : PlanarNorm) (ξ : Plane), 0 < φ.effHamiltonian ξ →
    ∃ p ∈ φ.cornerSet, 0 < ⟪ξ, φ.flatW p⟫_ℝ ∧ 0 < ⟪ξ, φ.flatV p⟫_ℝ ∧
      ⟪ξ, φ.flatW p⟫_ℝ * ⟪ξ, φ.flatV p⟫_ℝ / cross (φ.flatW p) (φ.flatV p) ≤ φ.effHamiltonian ξ

/-- **Step of Proposition 6.1** ("since
`min(ψ_{x_1}(x₀), ψ_{x_2}(x₀)) > 0`, we can find ... points `y_1, y_2^± ∈ B(x₀, r)` so that ...
`y_1 ∈ x₀ + int(Q_p)` and `y_2^± ∈ x₀ ± int(𝒬_p)`"): if `⟨ξ, w_p⟩ > 0` and `⟨ξ, v_p⟩ > 0`, there are directions
`e_1, e_2, e_3` with `⟨ξ, e_j⟩ > 0` such that `τ e_1 ∈ int(Q_p)`, `τ e_2 ∈ int(𝒬_p)`, `τ e_3 ∈ -int(𝒬_p)` for every
`τ > 0`. -/
def Prop61ConePointsStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ ξ : Plane, 0 < ⟪ξ, φ.flatW p⟫_ℝ → 0 < ⟪ξ, φ.flatV p⟫_ℝ →
    ∃ e₁ e₂ e₃ : Plane, 0 < ⟪ξ, e₁⟫_ℝ ∧ 0 < ⟪ξ, e₂⟫_ℝ ∧ 0 < ⟪ξ, e₃⟫_ℝ ∧
      ∀ τ : ℝ, 0 < τ → τ • e₁ ∈ interior (φ.flatCone p) ∧ τ • e₂ ∈ interior (φ.facetCone p) ∧
        τ • e₃ ∈ -interior (φ.facetCone p)

/-- **Step of Proposition 6.1**: Lemma 6.3 (`lemma:force-peel`),
in the corrected form of `Lemma63ForcePeelCorrectedStmt`, for an arbitrary flat cone `Q_p` instead of
`Q_p = [0, ∞)²` (the form applied, in the original coordinates): for `A` finite, `p ∈ 𝒩*` and
`z ≤_{Q_p} x`, if `y_1, y_2^±` lie in `ζ + int(Q_p)`, `ζ ± int(𝒬_p)` for every `ζ` of the parallelogram
`R = (z + Q_p) ∩ (x - Q_p)` and `min(u_A(y_1), u_A(y_2^±)) ≥ u_A(x) + 1`, then
`u_A(z) + ℓ^{int Q_p}(int(R) ∩ A) ≤ u_A(x)`, where `int(R) = (z + int Q_p) ∩ (x - int Q_p)` and `ℓ^{int Q_p}` is the
length of a longest chain for the strict order `y - x ∈ int(Q_p)`. -/
def Prop61ForcePeelStep : Prop :=
  ∀ (φ : PlanarNorm) (A : Set Plane), A.Finite → ∀ p ∈ φ.cornerSet, ∀ z x : Plane,
    ConeLE (φ.flatCone p) z x → ∀ y₁ y₂p y₂m : Plane,
      (∀ ζ : Plane, ConeLE (φ.flatCone p) z ζ → ConeLE (φ.flatCone p) ζ x →
        y₁ ∈ ζ +ᵥ interior (φ.flatCone p) ∧ y₂p ∈ ζ +ᵥ interior (φ.facetCone p) ∧
          y₂m ∈ ζ +ᵥ -interior (φ.facetCone p)) →
      height φ A x + 1 ≤ min (height φ A y₁) (min (height φ A y₂p) (height φ A y₂m)) →
      height φ A z + qLongestChain (interior (φ.flatCone p))
          ({c | ConeLE (interior (φ.flatCone p)) z c ∧ ConeLE (interior (φ.flatCone p)) c x} ∩ A) ≤
        height φ A x

/-- **Step of Proposition 6.1** (with the repair for strict chains):
if no two points of `L_{Q_p}(A)` share a coordinate and `L_{Q_p}^{-1}(B) ⊆ S`, then the longest chain of
`L_{Q_p}(A) ∩ B` (component-wise order) is at most the longest strict `int(Q_p)`-chain of `S ∩ A`. -/
def Prop61StrictChainStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ (A S B : Set Plane),
    (∀ y ∈ qLinearMap (φ.flatW p) (φ.flatV p) '' A, ∀ y' ∈ qLinearMap (φ.flatW p) (φ.flatV p) '' A,
      (y 0 = y' 0 ∨ y 1 = y' 1) → y = y') →
    qLinearMap (φ.flatW p) (φ.flatV p) ⁻¹' B ⊆ S →
      longestChain (qLinearMap (φ.flatW p) (φ.flatV p) '' A ∩ B) ≤
        qLongestChain (interior (φ.flatCone p)) (S ∩ A)

/-- **Step of Proposition 6.1** ("this transformation turns the
Poisson process of intensity `nf` to a Poisson process of intensity `nf |v_p × w_p|`"): for `p ∈ 𝒩*`, `U` open and
`f` admissible, the image under `L_{Q_p}` of the intensity `n f(x) dx` on `U` is `n g(z) dz` on `ℝ²` for every `n`,
with `g ≥ 0` bounded, in `L^∞_loc(ℝ²)`, and `g(z) = (w_p × v_p) f(z_1 w_p + z_2 v_p)` whenever
`L_{Q_p}^{-1}(z) = z_1 w_p + z_2 v_p ∈ U`. -/
def Prop61ImageIntensityStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ (U : Set Plane) (f : Plane → ℝ), IsOpen U → IsAdmissibleDensity U f →
    ∃ g : Plane → ℝ, (∀ z, 0 ≤ g z) ∧ (∃ M : ℝ, ∀ z, g z ≤ M) ∧
      (∀ K : Set Plane, IsCompact K → MemLp g ⊤ (volume.restrict K)) ∧
      (∀ z : Plane, z 0 • φ.flatW p + z 1 • φ.flatV p ∈ U →
        g z = cross (φ.flatW p) (φ.flatV p) * f (z 0 • φ.flatW p + z 1 • φ.flatV p)) ∧
      ∀ n : ℕ, (poissonIntensity U fun x => (n : ℝ) * f x).map (qLinearMap (φ.flatW p) (φ.flatV p)) =
        poissonIntensity Set.univ fun z => (n : ℝ) * g z

/-- **Step of Proposition 6.1** (`ψ(y) > u_*(x₀)` at the points
`y_1, y_2^±` near `x₀`): if `⟨Dψ(x₀), e⟩ > 0`, then `ψ(x₀ + τ e) > ψ(x₀)` for all small `τ > 0`. -/
def Prop61AscentStep : Prop :=
  ∀ (ψ : Plane → ℝ) (x₀ e : Plane), DifferentiableAt ℝ ψ x₀ → 0 < ⟪gradient ψ x₀, e⟫_ℝ →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ψ x₀ < ψ (x₀ + τ • e)

/-- **Step of Proposition 6.1** ("Dividing by `ζ` and taking the limit
`ζ → 0⁺` in eq. `eq:test-function-lower-bound`"): if `ψ(x₀ - ζd) + κζ ≤ ψ(x₀)` for all small `ζ > 0`, then
`κ ≤ ⟨Dψ(x₀), d⟩`. -/
def Prop61SlopeStep : Prop :=
  ∀ (ψ : Plane → ℝ) (x₀ d : Plane) (κ : ℝ), DifferentiableAt ℝ ψ x₀ →
    (∀ᶠ ζ in 𝓝[>] (0 : ℝ), ψ (x₀ - ζ • d) + κ * ζ ≤ ψ x₀) → κ ≤ ⟪gradient ψ x₀, d⟫_ℝ

/-- **Step of Proposition 6.1** (from the slope inequality to
eq. `eq:height-function-lower-bound`, through the sequence `x₀^{(n)}`): if `u_*(x₀) = a` is finite and,
for every `ε > 0`, the inequality `u_n(x - h) + K - ε ≤ u_n(x)` holds for all large `n` at every `x` near `x₀` where
`u_n(x) < a + θ`, then `u_*(x₀ - h) ≤ a - K`. (`u_*` is `lowerHalfRelaxedLimit`, eq. `eq:lower-half-relaxed`.) -/
def Prop61HalfRelaxedTransferStep : Prop :=
  ∀ (u : ℕ → Plane → ℝ) (x₀ h : Plane) (a K θ : ℝ), 0 < θ → lowerHalfRelaxedLimit u x₀ = (a : EReal) →
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ Metric.closedBall x₀ η,
      u n x < a + θ → u n (x - h) + (K - ε) ≤ u n x) →
    lowerHalfRelaxedLimit u (x₀ - h) ≤ ((a - K : ℝ) : EReal)

/-- **Step of Proposition 6.1** (eq. `eq:need-this-to-force-peels`):
for finite sets `A_n` and `ū_n = n^{-1/2} u_{A_n}`, if `u_*(y) > a + θ`, then for all large `n`, `u_{A_n}(y) ≥
u_{A_n}(x) + 1` at every `x` with `ū_n(x) < a + θ` (heights are integers). -/
def Prop61NeedThisToForcePeelsStep : Prop :=
  ∀ (φ : PlanarNorm) (A : ℕ → Set Plane), (∀ n, (A n).Finite) → ∀ (y : Plane) (a θ : ℝ),
    ((a + θ : ℝ) : EReal) < lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (A n)) y →
    ∀ᶠ n : ℕ in atTop, ∀ x : Plane, rescaledHeight φ n (A n) x < a + θ →
      height φ (A n) x + 1 ≤ height φ (A n) y

/-- **Step of Proposition 6.1** (eq. `eq:strict-inclusion`, and the
rectangle `R_ζ^{(n)}`, in the coordinates of `L = L_{Q_p}`): for `a, b, s, ζ > 0` and
`d = b w_p + a v_p` (so `L(d) = (b, a)`), the fixed coordinate rectangle
`B' = L(x₀) - ζ [(1 - s)(b, a), s(b, a)]` satisfies, for some `η > 0`:
(i) `L^{-1}(B') ⊆ int(R) = (x - ζd + int Q_p) ∩ (x - int Q_p)` for every `x ∈ B(x₀, η)`;
(ii) `L^{-1}(B') ⊆ B(x₀, ζ(a + b))`, where `L^{-1}(z) = z_1 w_p + z_2 v_p`. -/
def Prop61BoxStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ (x₀ : Plane) (a b s ζ : ℝ), 0 < a → 0 < b → 0 < s → 0 < ζ →
    ∃ η : ℝ, 0 < η ∧
      (∀ x ∈ Metric.closedBall x₀ η,
        qLinearMap (φ.flatW p) (φ.flatV p) ⁻¹'
            rect (qLinearMap (φ.flatW p) (φ.flatV p) x₀ - (ζ * (1 - s)) • pt b a)
              (qLinearMap (φ.flatW p) (φ.flatV p) x₀ - (ζ * s) • pt b a) ⊆
          {c | ConeLE (interior (φ.flatCone p)) (x - ζ • (b • φ.flatW p + a • φ.flatV p)) c ∧
            ConeLE (interior (φ.flatCone p)) c x}) ∧
      ∀ z ∈ rect (qLinearMap (φ.flatW p) (φ.flatV p) x₀ - (ζ * (1 - s)) • pt b a)
          (qLinearMap (φ.flatW p) (φ.flatV p) x₀ - (ζ * s) • pt b a),
        z 0 • φ.flatW p + z 1 • φ.flatV p ∈ Metric.closedBall x₀ (ζ * (a + b))

/-- **Step of Proposition 6.1** (the points of `R_ζ^{(n)}` stay close to
`x₀^{(n)}`): if `x - z = b w_p + a v_p` and `z ≤_{Q_p} c ≤_{Q_p} x`, then `‖x - c‖ ≤ a + b`. -/
def Prop61ParallelogramStep : Prop :=
  ∀ (φ : PlanarNorm), ∀ p ∈ φ.cornerSet, ∀ (a b : ℝ) (z c x : Plane),
    x - z = b • φ.flatW p + a • φ.flatV p → ConeLE (φ.flatCone p) z c → ConeLE (φ.flatCone p) c x →
      ‖x - c‖ ≤ a + b

/-! ## Arithmetic -/

/-- The rectangle `B' = c - ζ [(1 - s)(b, a), s(b, a)]` has sides `ζ(1 - 2s) b` and `ζ(1 - 2s) a`; if `g ≥ m` on
`B'`, then `2 (inf_{B'} g)^{1/2} |B'|^{1/2} ≥ 2 (1 - 2s) (mab)^{1/2} ζ` (the lower bound). -/
lemma ofReal_le_two_mul_iInf_rpow_mul_volume_rpow {g : Plane → ℝ} {m a b s ζ : ℝ} (c : Plane) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ≤ 1 / 2) (hζ : 0 ≤ ζ)
    (hg : ∀ z ∈ rect (c - (ζ * (1 - s)) • pt b a) (c - (ζ * s) • pt b a), m ≤ g z) :
    ENNReal.ofReal (2 * (1 - 2 * s) * Real.sqrt (m * a * b) * ζ) ≤
      2 * (⨅ z ∈ rect (c - (ζ * (1 - s)) • pt b a) (c - (ζ * s) • pt b a), ENNReal.ofReal (g z)) ^ (1 / 2 : ℝ) *
        volume (rect (c - (ζ * (1 - s)) • pt b a) (c - (ζ * s) • pt b a)) ^ (1 / 2 : ℝ) := by
  set B := rect (c - (ζ * (1 - s)) • pt b a) (c - (ζ * s) • pt b a) with hB
  set X := ζ * (1 - 2 * s) with hX
  have hX0 : 0 ≤ X := mul_nonneg hζ (by linarith)
  have h1 : ENNReal.ofReal m ≤ ⨅ z ∈ B, ENNReal.ofReal (g z) :=
    le_iInf₂ fun z hz => ENNReal.ofReal_le_ofReal (hg z hz)
  have hvol : volume B = ENNReal.ofReal (X * b) * ENNReal.ofReal (X * a) := by
    rw [hB, volume_rect]
    congr 2
    · simp only [PiLp.sub_apply, PiLp.smul_apply, pt_zero, smul_eq_mul, hX]; ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, pt_one, smul_eq_mul, hX]; ring
  have hXX : 0 ≤ X * b * (X * a) := by positivity
  have hsq : Real.sqrt m * Real.sqrt (X * b * (X * a)) = X * Real.sqrt (m * a * b) := by
    rw [show X * b * (X * a) = X ^ 2 * (a * b) by ring, Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX0,
      show m * a * b = m * (a * b) by ring, Real.sqrt_mul hm]
    ring
  have e1 : 2 * ENNReal.ofReal m ^ (1 / 2 : ℝ) * ENNReal.ofReal (X * b * (X * a)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (2 * (Real.sqrt m * Real.sqrt (X * b * (X * a)))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hm (by norm_num), ENNReal.ofReal_rpow_of_nonneg hXX (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_ofNat, mul_assoc]
  calc ENNReal.ofReal (2 * (1 - 2 * s) * Real.sqrt (m * a * b) * ζ)
      = 2 * ENNReal.ofReal m ^ (1 / 2 : ℝ) * ENNReal.ofReal (X * b * (X * a)) ^ (1 / 2 : ℝ) := by
        rw [e1, hsq]
        congr 1
        rw [hX]
        ring
    _ ≤ 2 * (⨅ z ∈ B, ENNReal.ofReal (g z)) ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) := by
        rw [hvol, ENNReal.ofReal_mul (mul_nonneg hX0 hb)]
        gcongr

/-- From `ofReal K < ℓ / n^{1/2}` (in `ℝ≥0∞`, `ℓ < ∞`, `n ≥ 1`): `K ≤ n^{-1/2} ℓ`. -/
lemma le_rpow_neg_half_mul_of_ofReal_lt {K : ℝ} {n : ℕ} (hn : 1 ≤ n) {ℓ : ℕ∞} (hℓ : ℓ ≠ ⊤)
    (h : ENNReal.ofReal K < (ℓ : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) :
    K ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ℓ.toNat : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ' : (ℓ : ℝ≥0∞) = ENNReal.ofReal (ℓ.toNat : ℝ) := by
    lift ℓ to ℕ using hℓ
    simp
  have hn' : (n : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((n : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg hn0.le (by norm_num)]
  rw [hℓ', hn', ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hn0 _)] at h
  have h' := (ENNReal.ofReal_lt_ofReal_iff'.1 h).1
  rw [Real.rpow_neg hn0.le, inv_mul_eq_div]
  exact h'.le

/-- Rescaling `u_A(z) + ℓ ≤ u_A(x)` (in `ℕ∞`, `A` finite) by `n^{-1/2}`: `ū_n(z) + n^{-1/2} ℓ ≤ ū_n(x)`. -/
lemma rescaledHeight_add_le_of_height_add_le {φ : PlanarNorm} {A : Set Plane} (hA : A.Finite) (n : ℕ)
    {x z : Plane} {ℓ : ℕ∞} (h : height φ A z + ℓ ≤ height φ A x) :
    rescaledHeight φ n A z + (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ℓ.toNat : ℝ) ≤ rescaledHeight φ n A x := by
  have hx := height_ne_top (φ := φ) hA x
  have hz := height_ne_top (φ := φ) hA z
  have hℓ : ℓ ≠ ⊤ := by
    intro h'
    rw [h', add_top, top_le_iff] at h
    exact hx h
  have h2 := ENat.toNat_le_toNat h hx
  rw [ENat.toNat_add hz hℓ] at h2
  simp only [rescaledHeight, heightReal]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)

/-- The margin of the argument by contradiction: if `0 < a, b` and `ab < m`, then with `s = (1 - ab/m)/4`,
`2ab < 2(1 - 2s)(mab)^{1/2}` (since `2(1 - 2s) = (m + ab)/m` and `m + ab > 2 (mab)^{1/2}`). -/
lemma two_mul_lt_margin {a b m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : a * b < m) :
    2 * (a * b) < 2 * (1 - 2 * ((1 - a * b / m) / 4)) * Real.sqrt (m * a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hmpos : 0 < m := hab.trans hm
  have ht : Real.sqrt (m * a * b) ^ 2 = m * a * b := Real.sq_sqrt (by positivity)
  have htpos : 0 < Real.sqrt (m * a * b) := Real.sqrt_pos.2 (by positivity)
  have h2t : 2 * Real.sqrt (m * a * b) < m + a * b := by
    nlinarith [mul_pos (sub_pos.2 hm) (sub_pos.2 hm), add_pos (add_pos htpos htpos) (add_pos hmpos hab)]
  have h12s : 2 * (1 - 2 * ((1 - a * b / m) / 4)) = (m + a * b) / m := by
    rw [add_div, div_self hmpos.ne']
    ring
  rw [h12s, div_mul_eq_mul_div, lt_div_iff₀ hmpos]
  nlinarith [mul_lt_mul_of_pos_right h2t htpos]

/-! ## The reduction -/

/-- Eq. `eq:height-function-lower-bound` at a fixed `ζ > 0`, for a
sequence of finite sets `A_n` and `ū_n = n^{-1/2} u_{A_n}`: if `u_*(x₀) = a₀` is finite, the points `y_1, y_2^±`
satisfy the cone conditions of Lemma 6.3 at every point of `B(x₀, ρ)`, and force a peel (eq.
`eq:need-this-to-force-peels`) wherever `ū_n < a₀ + θ`, if the coordinate rectangle `B` satisfies the inclusion of
`Prop61BoxStep` (i) near `x₀`, and if `n^{-1/2} ℓ(L(A_n) ∩ B) > K - ε` for all large `n`, then
`u_*(x₀ - ζd) ≤ a₀ - K`, `d = b w_p + a v_p` (Lemma 6.3 corrected, `Prop61ForcePeelStep`, and the transfer to the
half-relaxed limit, `Prop61HalfRelaxedTransferStep`). -/
lemma prop61_heightFunctionLowerBound (hF : Prop61ForcePeelStep) (hS : Prop61StrictChainStep)
    (hT : Prop61HalfRelaxedTransferStep) (hPar : Prop61ParallelogramStep)
    {φ : PlanarNorm} {p : Plane} (hp : p ∈ φ.cornerSet) {A : ℕ → Set Plane} (hA : ∀ n, (A n).Finite)
    (hNT : ∀ n : ℕ, ∀ y ∈ qLinearMap (φ.flatW p) (φ.flatV p) '' A n,
      ∀ y' ∈ qLinearMap (φ.flatW p) (φ.flatV p) '' A n, (y 0 = y' 0 ∨ y 1 = y' 1) → y = y')
    {x₀ y₁ y₂ y₃ : Plane} {a₀ θ ρ a b ζ K η : ℝ} (hθ : 0 < θ)
    (hu₀ : lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (A n)) x₀ = (a₀ : EReal))
    (hρ : ∀ ζ' ∈ Metric.closedBall x₀ ρ, y₁ - ζ' ∈ interior (φ.flatCone p) ∧
      y₂ - ζ' ∈ interior (φ.facetCone p) ∧ y₃ - ζ' ∈ -interior (φ.facetCone p))
    (hN : ∀ᶠ n : ℕ in atTop, ∀ x : Plane, rescaledHeight φ n (A n) x < a₀ + θ →
      height φ (A n) x + 1 ≤ min (height φ (A n) y₁) (min (height φ (A n) y₂) (height φ (A n) y₃)))
    (ha : 0 < a) (hb : 0 < b) (hζ : 0 < ζ) (hζρ : ζ * (a + b) < ρ / 2) (hη : 0 < η) {B : Set Plane}
    (hbox : ∀ x ∈ Metric.closedBall x₀ η, qLinearMap (φ.flatW p) (φ.flatV p) ⁻¹' B ⊆
      {c | ConeLE (interior (φ.flatCone p)) (x - ζ • (b • φ.flatW p + a • φ.flatV p)) c ∧
        ConeLE (interior (φ.flatCone p)) c x})
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (K - ε) <
      (longestChain (qLinearMap (φ.flatW p) (φ.flatV p) '' A n ∩ B) : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) :
    lowerHalfRelaxedLimit (fun n => rescaledHeight φ n (A n)) (x₀ - ζ • (b • φ.flatW p + a • φ.flatV p)) ≤
      ((a₀ - K : ℝ) : EReal) := by
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  set d := b • w + a • v with hd
  have hρ0 : 0 < ρ / 2 := (mul_pos hζ (add_pos ha hb)).trans hζρ
  refine hT _ x₀ (ζ • d) a₀ K θ hθ hu₀ fun ε hε => ⟨min η (ρ / 2), lt_min hη hρ0, ?_⟩
  filter_upwards [hK ε hε, hN, eventually_ge_atTop 1] with n hn hnN hn1
  intro x hx hux
  have hxη : x ∈ Metric.closedBall x₀ η := Metric.closedBall_subset_closedBall (min_le_left _ _) hx
  have hxρ : dist x x₀ ≤ ρ / 2 := (Metric.mem_closedBall.1 hx).trans (min_le_right _ _)
  have hxd : x - (x - ζ • d) = (ζ * b) • w + (ζ * a) • v := by
    rw [sub_sub_cancel, hd, smul_add, smul_smul, smul_smul]
  have hzx : ConeLE (φ.flatCone p) (x - ζ • d) x := by
    show x - (x - ζ • d) ∈ φ.flatCone p
    exact ⟨ζ * b, ζ * a, (mul_pos hζ hb).le, (mul_pos hζ ha).le, hxd⟩
  have hcond : ∀ ζ' : Plane, ConeLE (φ.flatCone p) (x - ζ • d) ζ' → ConeLE (φ.flatCone p) ζ' x →
      y₁ ∈ ζ' +ᵥ interior (φ.flatCone p) ∧ y₂ ∈ ζ' +ᵥ interior (φ.facetCone p) ∧
        y₃ ∈ ζ' +ᵥ -interior (φ.facetCone p) := by
    intro ζ' h1 h2
    have hd' : ‖x - ζ'‖ ≤ ζ * a + ζ * b := hPar φ p hp (ζ * a) (ζ * b) _ ζ' x hxd h1 h2
    have hζ'x : dist ζ' x ≤ ζ * a + ζ * b := by rw [dist_eq_norm, ← norm_neg, neg_sub]; exact hd'
    have hζ'ρ : ζ' ∈ Metric.closedBall x₀ ρ := by
      rw [Metric.mem_closedBall]
      linarith [dist_triangle ζ' x x₀]
    obtain ⟨k₁, k₂, k₃⟩ := hρ ζ' hζ'ρ
    exact ⟨mem_vadd_set_iff_sub_mem.2 k₁, mem_vadd_set_iff_sub_mem.2 k₂, mem_vadd_set_iff_sub_mem.2 k₃⟩
  have hFP := hF φ (A n) (hA n) p hp (x - ζ • d) x hzx y₁ y₂ y₃ hcond (hnN x hux)
  have hSC : longestChain (qLinearMap w v '' A n ∩ B) ≤ qLongestChain (interior (φ.flatCone p))
      ({c | ConeLE (interior (φ.flatCone p)) (x - ζ • d) c ∧ ConeLE (interior (φ.flatCone p)) c x} ∩ A n) :=
    hS φ p hp (A n) _ B (hNT n) (hbox x hxη)
  have hsum : height φ (A n) (x - ζ • d) + longestChain (qLinearMap w v '' A n ∩ B) ≤ height φ (A n) x :=
    (add_le_add le_rfl hSC).trans hFP
  have hℓ : longestChain (qLinearMap w v '' A n ∩ B) ≠ ⊤ := by
    intro htop
    rw [htop, add_top, top_le_iff] at hsum
    exact height_ne_top (hA n) x hsum
  have hH' := rescaledHeight_add_le_of_height_add_le (hA n) n hsum
  have hK' := le_rpow_neg_half_mul_of_ofReal_lt hn1 hℓ hn
  show rescaledHeight φ n (A n) (x - ζ • d) + (K - ε) ≤ rescaledHeight φ n (A n) x
  linarith

/-- The pathwise part of Proposition 6.1, for finite sets `A_n`
(the `X_{nf}(ω)`) and densities `g p` such that Proposition 3.1 (lower bound) and the absence of ties hold for the
images `L_{Q_p}(A_n)`, `p ∈ 𝒩*`, with `g p (L_{Q_p} x) = (w_p × v_p) f(x)` on `U`. -/
theorem prop61_pathwise (hC : Prop61CornerChoiceStep) (hCP : Prop61ConePointsStep)
    (hF : Prop61ForcePeelStep) (hS : Prop61StrictChainStep) (hAsc : Prop61AscentStep) (hSl : Prop61SlopeStep)
    (hT : Prop61HalfRelaxedTransferStep) (hN : Prop61NeedThisToForcePeelsStep) (hBox : Prop61BoxStep)
    (hPar : Prop61ParallelogramStep) {φ : PlanarNorm} {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hf : IsAdmissibleDensity U f) {A : ℕ → Set Plane} (hA : ∀ n, (A n).Finite) (g : Plane → Plane → ℝ)
    (hgval : ∀ p ∈ φ.cornerSet, ∀ z : Plane, z 0 • φ.flatW p + z 1 • φ.flatV p ∈ U →
      g p z = cross (φ.flatW p) (φ.flatV p) * f (z 0 • φ.flatW p + z 1 • φ.flatV p))
    (h31 : ∀ p ∈ φ.cornerSet, ∀ B ∈ coordRectangles,
      2 * (⨅ x ∈ B, ENNReal.ofReal (g p x)) ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) ≤
        liminf (fun n : ℕ => (longestChain (qLinearMap (φ.flatW p) (φ.flatV p) '' A n ∩ B) : ℝ≥0∞) /
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop)
    (hNT : ∀ p ∈ φ.cornerSet, ∀ n : ℕ, ∀ y ∈ qLinearMap (φ.flatW p) (φ.flatV p) '' A n,
      ∀ y' ∈ qLinearMap (φ.flatW p) (φ.flatV p) '' A n, (y 0 = y' 0 ∨ y 1 = y' 1) → y = y')
    {x₀ : Plane} (hx₀ : x₀ ∈ U) {ψ : Plane → ℝ} (hψ : IsSmoothTestFunctionAt ψ x₀)
    (htouch : TouchesFromBelowEReal ψ (lowerHalfRelaxedLimit fun n => rescaledHeight φ n (A n)) x₀)
    (hH : 0 < φ.effHamiltonian (gradient ψ x₀)) : f x₀ ≤ φ.effHamiltonian (gradient ψ x₀) := by
  set u : ℕ → Plane → ℝ := fun n => rescaledHeight φ n (A n) with hudef
  have hψd : DifferentiableAt ℝ ψ x₀ := hψ.differentiableAt
  obtain ⟨p, hp, ha, hb, hle⟩ := hC φ (gradient ψ x₀) hH
  have hbasis := PlanarNorm.isFlatConeBasis_flatW_flatV hp
  set ξ := gradient ψ x₀ with hξ
  set w := φ.flatW p with hw
  set v := φ.flatV p with hv
  set a := ⟪ξ, w⟫_ℝ with ha_def
  set b := ⟪ξ, v⟫_ℝ with hb_def
  have hJpos : 0 < cross w v := hbasis.2.2.1
  set J := cross w v with hJ
  set L := qLinearMap w v with hL
  refine le_trans ?_ hle
  rw [le_div_iff₀ hJpos]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, hr, hψu, hψx₀⟩ := htouch
  have hu₀ : lowerHalfRelaxedLimit u x₀ = ((ψ x₀ : ℝ) : EReal) := hψx₀.symm
  -- the points `y_1, y_2^±` of eq. `eq:lower-bound-super-solution-proof1`
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, hcone⟩ := hCP φ p hp ξ ha hb
  have hsmall : ∀ e : Plane, ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * ‖e‖ < r := fun e => by
    have hc : Tendsto (fun τ : ℝ => τ * ‖e‖) (𝓝 0) (𝓝 0) :=
      (continuous_mul_const ‖e‖).tendsto' 0 0 (zero_mul _)
    exact nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds hr))
  have hall := (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    ((hAsc ψ x₀ e₁ hψd he₁).and ((hAsc ψ x₀ e₂ hψd he₂).and ((hAsc ψ x₀ e₃ hψd he₃).and
      ((hsmall e₁).and ((hsmall e₂).and (hsmall e₃))))))
  obtain ⟨τ, hτ, hψ₁, hψ₂, hψ₃, hr₁, hr₂, hr₃⟩ := hall.exists
  have hτ0 : 0 < τ := hτ
  obtain ⟨hc₁, hc₂, hc₃⟩ := hcone τ hτ0
  set y₁ := x₀ + τ • e₁ with hy₁
  set y₂ := x₀ + τ • e₂ with hy₂
  set y₃ := x₀ + τ • e₃ with hy₃
  have hball : ∀ e : Plane, τ * ‖e‖ < r → x₀ + τ • e ∈ Metric.closedBall x₀ r := fun e he => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ0.le]
    exact he.le
  set δ := min (ψ y₁ - ψ x₀) (min (ψ y₂ - ψ x₀) (ψ y₃ - ψ x₀)) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ₁ : δ ≤ ψ y₁ - ψ x₀ := min_le_left _ _
  have hδ₂ : δ ≤ ψ y₂ - ψ x₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ ψ y₃ - ψ x₀ := (min_le_right _ _).trans (min_le_right _ _)
  set θ := δ / 2 with hθ
  have hθpos : 0 < θ := by positivity
  have hlow : ∀ e : Plane, τ * ‖e‖ < r → δ ≤ ψ (x₀ + τ • e) - ψ x₀ →
      ((ψ x₀ + θ : ℝ) : EReal) < lowerHalfRelaxedLimit u (x₀ + τ • e) := fun e he hδe =>
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith [hθ])) (hψu _ (hball e he))
  have hNall : ∀ᶠ n : ℕ in atTop, ∀ x : Plane, rescaledHeight φ n (A n) x < ψ x₀ + θ →
      height φ (A n) x + 1 ≤ min (height φ (A n) y₁) (min (height φ (A n) y₂) (height φ (A n) y₃)) := by
    filter_upwards [hN φ A hA y₁ (ψ x₀) θ (hlow e₁ hr₁ hδ₁), hN φ A hA y₂ (ψ x₀) θ (hlow e₂ hr₂ hδ₂),
      hN φ A hA y₃ (ψ x₀) θ (hlow e₃ hr₃ hδ₃)] with n h1 h2 h3 x hx
    exact le_min (h1 x hx) (le_min (h2 x hx) (h3 x hx))
  -- the cone conditions of Lemma 6.3 hold near `x₀`
  have hopen : ∀ᶠ ζ' in 𝓝 x₀, y₁ - ζ' ∈ interior (φ.flatCone p) ∧ y₂ - ζ' ∈ interior (φ.facetCone p) ∧
      y₃ - ζ' ∈ -interior (φ.facetCone p) := by
    have hcont : ∀ y : Plane, Tendsto (fun ζ' : Plane => y - ζ') (𝓝 x₀) (𝓝 (y - x₀)) := fun y =>
      tendsto_const_nhds.sub tendsto_id
    refine ((hcont y₁).eventually (isOpen_interior.mem_nhds ?_)).and
      (((hcont y₂).eventually (isOpen_interior.mem_nhds ?_)).and
        ((hcont y₃).eventually (isOpen_interior.neg.mem_nhds ?_)))
    · rw [hy₁, add_sub_cancel_left]; exact hc₁
    · rw [hy₂, add_sub_cancel_left]; exact hc₂
    · rw [hy₃, add_sub_cancel_left]; exact hc₃
  obtain ⟨ρ, hρ, hρball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hopen
  -- continuity of `f` at `x₀`
  set m := (a * b + f x₀ * J) / 2 with hm
  have hmJ : m / J < f x₀ := by rw [div_lt_iff₀ hJpos, hm]; linarith
  have hfev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ m < J * f x := by
    filter_upwards [hU.eventually_mem hx₀,
      (hf.2.2.continuousAt (hU.mem_nhds hx₀)).eventually (lt_mem_nhds hmJ)] with x hxU hx
    refine ⟨hxU, ?_⟩
    have := (div_lt_iff₀ hJpos).1 hx
    linarith
  obtain ⟨ρf, hρf, hρfball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hfev
  -- the margins
  have hab : 0 < a * b := mul_pos ha hb
  have hmab : a * b < m := by rw [hm]; linarith
  have hmpos : 0 < m := hab.trans hmab
  set s := (1 - a * b / m) / 4 with hs
  have hq : a * b / m < 1 := (div_lt_one hmpos).2 hmab
  have hq0 : 0 < a * b / m := div_pos hab hmpos
  have hspos : 0 < s := by rw [hs]; linarith
  have hshalf : s ≤ 1 / 2 := by rw [hs]; linarith
  set κ := 2 * (1 - 2 * s) * Real.sqrt (m * a * b) with hκ
  have hκgt : 2 * (a * b) < κ := two_mul_lt_margin ha hb hmab
  have hκpos : 0 < κ := by linarith
  -- the direction `d = b w_p + a v_p`
  set d := b • w + a • v with hd
  have hdnorm : ‖d‖ ≤ a + b := by
    calc ‖d‖ ≤ ‖b • w‖ + ‖a • v‖ := norm_add_le _ _
      _ = a + b := by
        rw [norm_smul, norm_smul, hbasis.1, hbasis.2.1, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg ha.le]
        ring
  have hinner : ⟪ξ, d⟫_ℝ = 2 * (a * b) := by
    simp only [hd, ha_def, hb_def, inner_add_right, inner_smul_right]
    ring
  set ζ₀ := min (ρ / 2) (min ρf r) / (a + b) with hζ₀
  have hζ₀pos : 0 < ζ₀ := div_pos (lt_min (half_pos hρ) (lt_min hρf hr)) (add_pos ha hb)
  -- eq. `eq:test-function-lower-bound`: `ψ(x₀ - ζd) + κζ ≤ ψ(x₀)` for `0 < ζ < ζ₀`
  have hmain : ∀ ζ ∈ Ioo (0 : ℝ) ζ₀, ψ (x₀ - ζ • d) + κ * ζ ≤ ψ x₀ := by
    rintro ζ ⟨hζ, hζlt⟩
    have hζab : ζ * (a + b) < min (ρ / 2) (min ρf r) := (lt_div_iff₀ (add_pos ha hb)).1 hζlt
    have hζρ : ζ * (a + b) < ρ / 2 := hζab.trans_le (min_le_left _ _)
    have hζρf : ζ * (a + b) < ρf := hζab.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hζr : ζ * (a + b) < r := hζab.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨η₁, hη₁, hbox, hboxc⟩ := hBox φ p hp x₀ a b s ζ ha hb hspos hζ
    set B' := rect (L x₀ - (ζ * (1 - s)) • pt b a) (L x₀ - (ζ * s) • pt b a) with hB'
    have hgB' : ∀ z ∈ B', m ≤ g p z := by
      intro z hz
      have hzU := hρfball (Metric.closedBall_subset_closedBall hζρf.le (hboxc z hz))
      rw [hgval p hp z hzU.1]
      exact hzU.2.le
    have hlim := h31 p hp B' (rect_mem_coordRectangles _ _)
    have harith := ofReal_le_two_mul_iInf_rpow_mul_volume_rpow (L x₀) hmpos.le ha.le hb.le hshalf hζ.le hgB'
    have hκζ : 0 < κ * ζ := mul_pos hκpos hζ
    have hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (κ * ζ - ε) <
        (longestChain (L '' A n ∩ B') : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := fun ε hε =>
      eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_ofReal_iff hκζ).2 (by linarith)).trans_le
        (harith.trans hlim))
    have hTr : lowerHalfRelaxedLimit u (x₀ - ζ • d) ≤ ((ψ x₀ - κ * ζ : ℝ) : EReal) :=
      prop61_heightFunctionLowerBound hF hS hT hPar hp hA (hNT p hp) hθpos hu₀ hρball hNall ha hb hζ hζρ hη₁
        hbox hK
    have hψζ : ((ψ (x₀ - ζ • d) : ℝ) : EReal) ≤ lowerHalfRelaxedLimit u (x₀ - ζ • d) := by
      refine hψu _ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hζ.le]
      linarith [mul_le_mul_of_nonneg_left hdnorm hζ.le]
    have := EReal.coe_le_coe_iff.1 (hψζ.trans hTr)
    linarith
  have hsl : κ ≤ ⟪ξ, d⟫_ℝ :=
    hSl ψ x₀ d κ hψd (Filter.mem_of_superset (Ioo_mem_nhdsGT hζ₀pos) fun ζ hζ => hmain ζ hζ)
  linarith

/-- **Proposition 6.1** (`prop:conditional-supersolution`), from
Proposition 3.1 (`Prop31LongestChainStmt`, applied to the image processes `L_{Q_p}(X_{nf})`, `p ∈ 𝒩*`), the no-ties
step of Proposition 3.1 (`Prop31NoTiesStep`), the measurability and injectivity of `L_{Q_p}`
(`Lemma42LinearBijectionStep`) and the steps above. The event of probability one is the
intersection over the countable set `𝒩*` of the events of Proposition 3.1 and of `Prop31NoTiesStep` for the image
processes, with the a.s. finiteness of the `X_{nf}`; on it, `prop61_pathwise` applies. -/
theorem prop61_of_steps (h31 : Prop31LongestChainStmt.{u}) (hNT : Prop31NoTiesStep.{u})
    (hLB : Lemma42LinearBijectionStep) (hC : Prop61CornerChoiceStep) (hCP : Prop61ConePointsStep)
    (hF : Prop61ForcePeelStep) (hS : Prop61StrictChainStep) (hI : Prop61ImageIntensityStep)
    (hAsc : Prop61AscentStep) (hSl : Prop61SlopeStep) (hT : Prop61HalfRelaxedTransferStep)
    (hN : Prop61NeedThisToForcePeelsStep) (hBox : Prop61BoxStep) (hPar : Prop61ParallelogramStep) :
    Prop61ConditionalSupersolutionStmt.{u} := by
  intro φ U f hU hUb hf Ω _ P _ X hX
  choose! g hg0 hgM hgloc hgval hgmap using fun p (hp : p ∈ φ.cornerSet) => hI φ p hp U f hU hf
  have hY : ∀ p ∈ φ.cornerSet, ∀ n : ℕ, IsPoissonPointProcess P
      (fun ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω)
      (poissonIntensity Set.univ fun z => (n : ℝ) * g p z) :=
    fun p hp n => by rw [← hgmap p hp n]; exact (hX n).image (hLB φ p hp).1 (hLB φ p hp).2
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ (hf.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by rwa [inter_univ] at hω
  have h31all := (ae_ball_iff φ.countable_cornerSet).2 fun p hp =>
    h31 (g p) (hg0 p hp) (hgloc p hp) Ω P (fun n ω => qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω) (hY p hp)
  have hNTall : ∀ᵐ ω ∂P, ∀ p ∈ φ.cornerSet, ∀ n : ℕ, ∀ y ∈ qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω,
      ∀ y' ∈ qLinearMap (φ.flatW p) (φ.flatV p) '' X n ω, (y 0 = y' 0 ∨ y 1 = y' 1) → y = y' := by
    refine (ae_ball_iff φ.countable_cornerSet).2 fun p hp => ae_all_iff.2 fun n => ?_
    obtain ⟨M, hM⟩ := hgM p hp
    refine hNT Ω P _ _ (hY p hp n) fun K _ => ⟨(n : ℝ) * M, fun B hB _ => ?_⟩
    rw [poissonIntensity_apply _ _ hB, inter_univ, ← setLIntegral_const]
    exact lintegral_mono fun z =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hM z) (Nat.cast_nonneg _))
  filter_upwards [h31all, hNTall, hfin] with ω h31ω hNTω hfinω
  intro x₀ hx₀ ψ hψ htouch hH
  exact prop61_pathwise hC hCP hF hS hAsc hSl hT hN hBox hPar hU hf hfinω g hgval
    (fun p hp B hB => (h31ω p hp B hB).2) hNTω hx₀ hψ htouch hH

end ParetoPeeling
