import ParetoPeeling.Defs.NDS
import ParetoPeeling.Defs.Poisson

/-! # Literature input: complete convergence of the longest chain in the unit square

Input for Proposition 3.1 (`prop:longest-chain-convergence`), checked
against its source, arXiv:1508.01565. It is proved as `longestChainBoxInput_holds`.
-/

open MeasureTheory
open scoped ENNReal

namespace ParetoPeeling

/-- **Literature input**: J. Calder, *A direct verification argument for the
Hamilton-Jacobi equation continuum limit of nondominated sorting*, Nonlinear Anal. 141 (2016) 88-108 (arXiv:1508.01565;
`calder2016direct` = [Cal16] in the paper's bibliography), **Theorem 3**, in dimension `d = 2`, with `c₂ = 2`.

Source text ([Cal16, Section 3, Theorem 3]):
> **Theorem 3.** For `t > 0`, let `L_t = ℓ(Π_t ∩ [0,1]^d)`. Let `{t_n}_{n∈ℕ}` be an increasing sequence of positive real
> numbers such that `∑_{n=1}^∞ exp(-ε t_n^{1/d}) < ∞` for all `ε > 0`. Then `t_n^{-1/d} L_{t_n} ⟶ c_d` completely as
> `n → ∞`.

with, on the same page: "a sequence of random variables `X_1, X_2, …` *converges completely* to a random variable `X` if
`∑_{n=1}^∞ P(|X_n - X| > ε) < ∞` for all `ε > 0`. […] The advantage of complete convergence is that it depends only on the
distributions of `X_n` and `X`, and not on any particular construction of the random variables." Here `Π_t` is a Poisson
point process of constant intensity `t` on `ℝ^d` (Kingman's count definition on bounded Borel sets, [Cal16, Section 2]) and
`ℓ` is the length of a longest chain for the coordinatewise order.

The source's own status remark: "We believe Theorem 3 is likely well-known in the probability literature, but to the best
of our knowledge it has not been published. For the sake of completeness, we have sketched the proof of Theorem 3 in the
appendix" (proof sketch in the appendix *Complete convergence for longest chain problem*, via Talagrand's concentration
inequality for configuration functions and Bollobás-Winkler's bounds on `E[ℓ_n]`).

The constant. `c_d` is the limit in probability of `n^{-1/d} ℓ(X_1, …, X_n)` for i.i.d. uniform points of `[0,1]^d`
(Hammersley for `d = 2`, Bollobás-Winkler for `d ≥ 3`); [Cal16, Section 3]: "Aside from `c_2 = 2`, the exact values of
`c_d` are still unknown", the value `c_2 = 2` being due to Logan-Shepp and Vershik-Kerov (1977); the paper cites it from
Aldous-Diaconis.

Formalization. `d = 2`; "increasing" is read as `StrictMono` (the weaker input); the processes `Y n` are Poisson point
processes (`IsPoissonPointProcess`, counts on every measurable set of finite mean measure, so at least Calder's bounded
Borel sets) of constant intensity `t n` on `ℝ²`, all on one probability space with an arbitrary joint law, which complete
convergence permits; `rect 0 (pt 1 1)` is `[0,1]²`. Junk: `toReal ⊤ = 0` occurs only on the null event
`{Y n ∩ [0,1]² infinite}` (`IsPoissonPointProcess.ae_finite_inter`); `P` is applied to the events as an outer measure. -/
def LongestChainBoxInput : Prop :=
  ∀ t : ℕ → ℝ, StrictMono t → (∀ n, 0 < t n) →
    (∀ ε : ℝ, 0 < ε → Summable fun n => Real.exp (-(ε * Real.sqrt (t n)))) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (Y n) (poissonIntensity Set.univ fun _ => t n)) →
      ∀ ε : ℝ, 0 < ε →
        ∑' n, P {ω | ε < |(longestChain (Y n ω ∩ rect 0 (pt 1 1)) : ℝ≥0∞).toReal / Real.sqrt (t n) - 2|} ≠ ⊤

end ParetoPeeling
