import ParetoPeeling.Steps.Thm81.IsotropicShellIntensity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Almost-sure consequences of exponential probability bounds. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Exponentially small exceptional events occur only finitely often;
no independence or measurability of the individual events is needed. -/
theorem ae_eventually_notMem_of_exponential_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ n, P (A n) ≤ ENNReal.ofReal (Real.exp (-c * n))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  apply MeasureTheory.ae_eventually_notMem
  have hsum : Summable (fun n : ℕ => Real.exp (-c * n)) := by
    convert Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc) using 1
    ext n
    congr 1
    ring
  apply ne_top_of_le_ne_top (lt_top_iff_ne_top.mp hsum.tsum_ofReal_lt_top)
  exact ENNReal.tsum_le_tsum hbound

/-- On a probability-one event, a sequence of finite restricted Poisson clouds
has the uniform shell-growth bound eventually. -/
theorem poisson_ae_eventually_isotropicShell_height_lower {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (N : ℕ → ℕ)
    (h ε : ℕ → ℝ)
    (hY : ∀ k, IsPoissonPointProcess P (Y k) (poissonIntensity U (N k)))
    (hh : ∀ k, 0 < h k) (hε : ∀ k, 0 ≤ ε k) (hgap : ∀ k, 4 * ε k < h k)
    (hsub : ∀ k ℓ, ℓ < k → ∀ j s, isotropicShellCell (h k) (ε k) ℓ j s ⊆ U)
    (hmean : ∀ k, Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤
      (N k : ℝ) * (2 * ε k) ^ d) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (Y k ω).Finite →
      ∀ x : Space d, (∀ j, |x j| ≤ ε k) → (k : ℝ) / 4 ≤ heightReal linfNorm (Y k ω) x := by
  have hd : (0 : ℝ) < 8 * ((d * 2 : ℕ) : ℝ) := by
    have : 0 < d := Nat.zero_lt_of_lt i.isLt
    positivity
  let A : ℕ → Set Ω := fun k => {ω | (Y k ω).Finite ∧ ∃ x : Space d,
    (∀ j, |x j| ≤ ε k) ∧ heightReal linfNorm (Y k ω) x < (k : ℝ) / 4}
  have htail : ∀ k, P (A k) ≤ ENNReal.ofReal (Real.exp (-(1 / (8 * ((d * 2 : ℕ) : ℝ))) * k)) := by
    intro k
    convert poisson_restricted_isotropicShell_height_le_tail i (hY k) (hh k) (hε k)
      (hgap k) k (hsub k) (hmean k) using 1
    congr 2
    ring
  filter_upwards [ae_eventually_notMem_of_exponential_bound P A (one_div_pos.mpr hd) htail] with ω hω
  filter_upwards [hω] with k hk hf x hx
  by_contra hnot
  exact hk ⟨hf, x, hx, lt_of_not_ge hnot⟩

end ParetoPeeling.HigherDim
