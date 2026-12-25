import ParetoPeeling.Defs.NDS
import ParetoPeeling.Defs.Poisson

/-! # Statements: preliminaries from nondominated sorting (Section 3)

Statements of Propositions 3.1-3.2 (Section 3.3, "Convergence of the longest chain")
and Lemma 3.1 (Section 3.4, "Isomorphism between versions of nondominated sorting"), as
`Prop`s. No proofs here.

Notation (see `ParetoPeeling.Defs.NDS`, `ParetoPeeling.Defs.Poisson`): `ℓ` = `longestChain`, `ℓ^Q` = `qLongestChain Q`,
`𝓑` = `coordRectangles`, `S_v` = `ndsSimplex v`, `L_Q` = `qLinearMap w v` for a pair `(w, v)` of extremal directions
of `Q` (`IsExtremalPair`), `v × w` = `cross v w`, `|B|` = `volume B`. "`X_{nf}` is a Poisson process in `ℝ²` of
intensity `nf`" is `IsPoissonPointProcess P (X n) (poissonIntensity Set.univ fun x => n * f x)`.

Random data. Propositions 3.1 and 3.2 quantify over an *arbitrary* sequence
`X : ℕ → Ω → Set Plane` on one probability space with each `X n` a Poisson point process of intensity `nf`: no
coupling across `n` is assumed (see the module docstring of `ParetoPeeling.Defs.Poisson`).

Carriers. `n^{-1/2} ℓ(⋯)`, `sup_B f`, `inf_B f`, `|B|` and the `limsup`/`liminf` are taken in `ℝ≥0∞`, so no junk
value of `sSup`, `Filter.limsup` or `Real.rpow` is used: `ℓ` is `ℕ∞`-valued (cast to `ℝ≥0∞`), `sup_B f` may be `⊤` for
an `f` which is only locally essentially bounded, and `(n : ℝ≥0∞)^{1/2} = 0` only for `n = 0`, which does not affect
`limsup`/`liminf` along `atTop`. `sup_B f` and `inf_B f` are the pointwise supremum and infimum of the given
representative `f`, as printed; since `ess inf_B f ≥ inf_B f` and `ess sup_B f ≤ sup_B f`, this is implied by the
version with essential bounds. Equality in law `=^𝒟` is Mathlib's `IdentDistrib`, which includes the
(a.e.-)measurability of both random variables, so it is not vacuous for non-measurable maps.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace Pointwise

namespace ParetoPeeling

universe u u'

/-- **Proposition 3.1** (`prop:longest-chain-convergence`; cited
[Hammersley 1972; Calder-Esedoglu-Hero 2015]), **as printed**: let `f ∈ L^∞_loc(ℝ²)` be non-negative and, for each
`n`, let `X_{nf}` be a Poisson process in `ℝ²` of intensity `nf`. On an event of probability 1, for all `B ∈ 𝓑`,
`limsup_n n^{-1/2} ℓ(X_{nf} ∩ B) ≤ 2 (sup_B f)^{1/2} |B|^{1/2}` and
`liminf_n n^{-1/2} ℓ(X_{nf} ∩ B) ≥ 2 (inf_B f)^{1/2} |B|^{1/2}`.

`f ∈ L^∞_loc(ℝ²)` is: `f ∈ L^∞(K)` for every compact `K` (`MemLp f ⊤ (volume.restrict K)`).

Sources. [CEH15] = Calder-Esedoglu-Hero, *A PDE-based approach to nondominated
sorting*, SIAM J. Numer. Anal. 53 (2015) (arXiv:1310.2498), is a numerical-scheme paper and contains no longest-chain
result for rectangles; its introduction (pp. 2-3) recalls that Hammersley [Ham72] treated `n` i.i.d. uniform points in
`[0,1]²` and proved convergence *in probability* of `n^{-1/2} ℓ` by subadditive ergodic theory, `c = 2` being due to
Vershik-Kerov and Logan-Shepp. The closest published statements are: Calder, *A direct verification argument ...*,
Nonlinear Anal. 141 (2016) (arXiv:1508.01565, [Cal16] in the paper), Theorem 3: for a unit-rate Poisson process `Π_t`
of intensity `t`, `t_n^{-1/2} ℓ(Π_{t_n} ∩ [0,1]²) → 2` completely whenever `Σ_n exp(-ε t_n^{1/2}) < ∞` for all `ε > 0`
(e.g. `t_n = n`), for any construction of the processes; and Calder, *Minicourse: PDEs for data peeling* ([Cal]),
Corollary 1 (Section 3.1): for a fixed rectangle `R`, `n^{-1/2} ℓ(X_n ∩ R) → 2 |R|^{1/2}` a.s., `X_n` homogeneous
Poisson of intensity `n`. Both are for constant intensity and a fixed rectangle; the extension to `f ∈ L^∞_loc` and to
all `B ∈ 𝓑` on one event is the paper's sketch. With no coupling across `n` the statement follows
from the coupling-free complete convergence of [Cal16, Theorem 3] by Borel-Cantelli; the sketch's route through the
subadditive ergodic theorem needs the scaling coupling `X_n = n^{-1/2} X`. -/
def Prop31LongestChainStmt : Prop :=
  ∀ f : Plane → ℝ, (∀ x, 0 ≤ f x) → (∀ K : Set Plane, IsCompact K → MemLp f ⊤ (volume.restrict K)) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity Set.univ fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ B ∈ coordRectangles,
        limsup (fun n : ℕ => (longestChain (X n ω ∩ B) : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
            2 * (⨆ x ∈ B, ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) ∧
          2 * (⨅ x ∈ B, ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) * volume B ^ (1 / 2 : ℝ) ≤
            liminf (fun n : ℕ => (longestChain (X n ω ∩ B) : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop

/-- **Proposition 3.2** (`prop:nds-consistency`; cited
[Calder-Esedoglu-Hero 2015; Calder, minicourse]), **as printed**: let `f ∈ L^∞_loc(ℝ²)` be non-negative and, for each
`n`, let `X_{nf}` be a Poisson process in `ℝ²` of intensity `nf`. With probability one, for any `v ∈ (0, ∞)²` and
`x ∈ ℝ²`, `limsup_n n^{-1/2} ℓ((x + S_v) ∩ X_{nf}) ≤ (sup_{x + S_v} f / (v₁ v₂))^{1/2}`.

Sources. [CEH15] (SIAM J. Numer. Anal. 53, arXiv:1310.2498) contains no
longest-chain result for simplices. [Cal] (*Minicourse: PDEs for data peeling*), Lemma 5.3 (Section 5.2): for any
`v ∈ (0,∞)^d` and `x ∈ ℝ^d`, with probability one, `limsup_n n^{-1/d} ℓ((x + S_v) ∩ X_{nf}) ≤ (c_d/d)
(sup_{x + S_v} f / (v₁⋯v_d))^{1/d}` (and the matching `liminf` with `inf`), which for `d = 2`, `c₂ = 2` is the
printed bound, but for each fixed `(v, x)`. Calder, Nonlinear Anal. 141 (2016) (arXiv:1508.01565), Lemma 2: for
constant intensity and fixed `x, v`, `t_n^{-1/d} ℓ(Π_{t_n} ∩ S_{x,v}) → c_d / (d (v₁⋯v_d)^{1/d})` completely, for any
construction of the processes. The printed version holds on one event for all `(v, x)` simultaneously and for
`f ∈ L^∞_loc`; the paper gives no proof of this uniformity (it needs an approximation argument). -/
def Prop32NDSConsistencyStmt : Prop :=
  ∀ f : Plane → ℝ, (∀ x, 0 ≤ f x) → (∀ K : Set Plane, IsCompact K → MemLp f ⊤ (volume.restrict K)) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Set Plane),
      (∀ n : ℕ, IsPoissonPointProcess P (X n) (poissonIntensity Set.univ fun x => (n : ℝ) * f x)) →
      ∀ᵐ ω ∂P, ∀ v : Plane, 0 < v 0 → 0 < v 1 → ∀ x : Plane,
        limsup (fun n : ℕ =>
            (longestChain ((x +ᵥ ndsSimplex v) ∩ X n ω) : ℝ≥0∞) / (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) atTop ≤
          ((⨆ y ∈ x +ᵥ ndsSimplex v, ENNReal.ofReal (f y)) / ENNReal.ofReal (v 0 * v 1)) ^ (1 / 2 : ℝ)

/-- **Lemma 3.1** (`lemma:nds-change-of-variables`),
**as printed**: let `Q` be a proper cone with extremal directions `w, v` (`Q = {aw + bv | a, b ≥ 0}`). If
`X_g` is a Poisson point process of intensity `g ∈ C(ℝ²)`, then
`ℓ^Q(X_g ∩ A) = ℓ(L_Q(X_g ∩ A)) =^𝒟 ℓ(X_{g'} ∩ L_Q(A))` for all finite subsets `A` of `ℝ²`, where `g' = |v × w| g`.

Formalization: the first equality is deterministic (for every `ω`); `X_{g'}` is any Poisson point process of
intensity `g'`, on any probability space. The intensity `g` of a Poisson process is non-negative (implicit in the
text).

Two points about the printed statement (see `Lemma31NDSChangeOfVariablesCorrectedStmt`). (i) For a *finite* `A`
and a continuous `g`, `X_g ∩ A = ∅` and `X_{g'} ∩ L_Q(A) = ∅` a.s. (finite sets are Lebesgue-null), so both sides
are a.s. `0` and the statement holds trivially, for any `g'`; its consumers apply it to a
rhombus `L_Q^{-1}(B')`. (ii) For a set `A` of positive measure, `L_Q(X_g)` is a Poisson process of intensity
`|v × w| g(L_Q^{-1} z)` (change of variables, `|det L_Q^{-1}| = |w × v|`), not `|v × w| g(z)`. -/
def Lemma31NDSChangeOfVariablesStmt : Prop :=
  ∀ (Q : Set Plane) (w v : Plane), IsProperCone Q → IsExtremalPair Q w v →
    ∀ g : Plane → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Set Plane),
      IsPoissonPointProcess P X (poissonIntensity Set.univ g) →
    ∀ (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → Set Plane),
      IsPoissonPointProcess P' Y (poissonIntensity Set.univ fun z => |cross v w| * g z) →
    ∀ A : Set Plane, A.Finite →
      (∀ ω, qLongestChain Q (X ω ∩ A) = longestChain (qLinearMap w v '' (X ω ∩ A))) ∧
        IdentDistrib (fun ω => longestChain (qLinearMap w v '' (X ω ∩ A)))
          (fun ω' => longestChain (Y ω' ∩ qLinearMap w v '' A)) P P'

/-- **Lemma 3.1, corrected** (`lemma:nds-change-of-variables`): as `Lemma31NDSChangeOfVariablesStmt`, for every
Borel set `A ⊆ ℝ²` instead of every finite `A`, and with the intensity `g_Q(z) = |v × w| g(L_Q^{-1} z)` of the image
process, where `L_Q^{-1}(a, b) = aw + bv` (eq. `eq:q-linear-map`). This is the form used
(`A` a rhombus); for a finite `A` it reduces to the printed statement (both sides are then a.s. `0`). -/
def Lemma31NDSChangeOfVariablesCorrectedStmt : Prop :=
  ∀ (Q : Set Plane) (w v : Plane), IsProperCone Q → IsExtremalPair Q w v →
    ∀ g : Plane → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Set Plane),
      IsPoissonPointProcess P X (poissonIntensity Set.univ g) →
    ∀ (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → Set Plane),
      IsPoissonPointProcess P' Y
        (poissonIntensity Set.univ fun z => |cross v w| * g (z 0 • w + z 1 • v)) →
    ∀ A : Set Plane, MeasurableSet A →
      (∀ ω, qLongestChain Q (X ω ∩ A) = longestChain (qLinearMap w v '' (X ω ∩ A))) ∧
        IdentDistrib (fun ω => longestChain (qLinearMap w v '' (X ω ∩ A)))
          (fun ω' => longestChain (Y ω' ∩ qLinearMap w v '' A)) P P'

end ParetoPeeling
