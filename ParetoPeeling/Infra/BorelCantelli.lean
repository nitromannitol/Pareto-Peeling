import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Borel-Cantelli for an arbitrary coupling

The almost-sure statements of the paper about the sequence `(X_{nf})_n` (Proposition 3.1;
Proposition 3.2) are formalized for an ARBITRARY joint law of the sequence (`Defs/Poisson.lean`).
The tool that makes them coupling-free is the first Borel-Cantelli lemma: its hypothesis
`∑ₙ P(Eₙ) < ∞` involves only the marginal probabilities `P(Eₙ)`, i.e. the law of each `X_{nf}` separately.

* `ae_eventually_not_mem_of_tsum_ne_top`, `ae_forall_eventually_not_mem`: Borel-Cantelli, for one and for countably many
  sequences of events (Mathlib's `MeasureTheory.ae_eventually_notMem` and `ae_all_iff`);
* `CompletelyConvergesTo` (complete convergence, [Cal16, p. 9]) and `CompletelyConvergesTo.ae_tendsto`: complete
  convergence implies almost sure convergence, whatever the joint law;
* `summable_exp_neg_mul_sqrt`: `∑ₙ exp(-ε √(c (n+1))) < ∞`, i.e. condition (eq:seqreq) of [Cal16, Theorem 3] in `d = 2`
  for the sequence `t_n = c (n+1)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ParetoPeeling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Borel-Cantelli lemma** (first half), for an arbitrary coupling: if `∑ₙ P(Eₙ) < ∞`, then almost surely
`ω ∉ Eₙ` for all large `n`. Only the marginal probabilities `P(Eₙ)` enter the hypothesis. -/
theorem ae_eventually_not_mem_of_tsum_ne_top {E : ℕ → Set Ω} (h : ∑' n, P (E n) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n :=
  ae_eventually_notMem h

/-- **Borel-Cantelli lemma** for countably many sequences of events at once: if `∑ₙ P(E i n) < ∞` for every `i` in a
countable index set, then almost surely, for every `i`, `ω ∉ E i n` for all large `n` (one event of probability one,
uniform in `i`). -/
theorem ae_forall_eventually_not_mem {ι : Type*} [Countable ι] {E : ι → ℕ → Set Ω}
    (h : ∀ i, ∑' n, P (E i n) ≠ ∞) : ∀ᵐ ω ∂P, ∀ i, ∀ᶠ n in atTop, ω ∉ E i n :=
  ae_all_iff.2 fun i => ae_eventually_notMem (h i)

/-- Summability of a sequence in `ℝ≥0∞` is unchanged by dropping its first term: `∑ₙ aₙ < ∞` as soon as
`∑ₙ aₙ₊₁ < ∞` and `a₀ < ∞`. -/
theorem tsum_ne_top_of_tsum_succ_ne_top {a : ℕ → ℝ≥0∞} (h0 : a 0 ≠ ∞) (h : ∑' n, a (n + 1) ≠ ∞) :
    ∑' n, a n ≠ ∞ := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact ENNReal.add_ne_top.2 ⟨h0, h⟩

/-- **Complete convergence** of real random variables `Y n` to a constant `c` ([Cal16, p. 9], after Hsu-Robbins):
`∑ₙ P(|Y n - c| > ε) < ∞` for every `ε > 0`. As [Cal16] stresses, it depends only on the laws of the `Y n`, not on their
joint law. `P` is applied to the events as an outer measure (no measurability of `Y n` is needed below). -/
def CompletelyConvergesTo (P : Measure Ω) (Y : ℕ → Ω → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∑' n, P {ω | ε < |Y n ω - c|} ≠ ∞

/-- **Complete convergence implies almost sure convergence**, for every joint law of the sequence (Borel-Cantelli
along `ε = 1/(k+1)`). -/
theorem CompletelyConvergesTo.ae_tendsto {Y : ℕ → Ω → ℝ} {c : ℝ} (h : CompletelyConvergesTo P Y c) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 c) := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | 1 / ((k : ℝ) + 1) < |Y n ω - c|} :=
    fun k => ae_eventually_notMem (h _ (by positivity))
  filter_upwards [ae_all_iff.2 hk] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [not_lt] at this
  rw [Real.dist_eq]
  exact this.trans_lt hk

/-- `∑ₙ exp(-ε √(c (n+1))) < ∞` for `ε > 0`, `c > 0`: the sequence `t_n = c (n+1)` satisfies condition (eq:seqreq) of
[Cal16, Theorem 3] in dimension `d = 2`. Proof: `exp x ≥ x⁴/4!` gives `exp(-ε √(c(n+1))) ≤ 24 / (ε⁴ c² (n+1)²)`. -/
theorem summable_exp_neg_mul_sqrt {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    Summable fun n : ℕ => Real.exp (-(ε * Real.sqrt (c * ((n : ℝ) + 1)))) := by
  have hs : Summable fun n : ℕ => 24 / (ε ^ 4 * c ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two) |>.congr
      fun n => by push_cast; ring
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hs
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set x := ε * Real.sqrt (c * ((n : ℝ) + 1)) with hx
  have hx0 : 0 < x := by positivity
  have hx4 : x ^ 4 = ε ^ 4 * c ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [hx, mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]
    ring
  have hexp : x ^ 4 / 24 ≤ Real.exp x := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx0.le 4
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have h4 : 0 < x ^ 4 := by positivity
  calc (1 : ℝ) = 24 / x ^ 4 * (x ^ 4 / 24) := by field_simp
    _ ≤ 24 / x ^ 4 * Real.exp x := by gcongr
    _ = 24 / (ε ^ 4 * c ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) * Real.exp x := by
      rw [hx4]; field_simp

end ParetoPeeling
