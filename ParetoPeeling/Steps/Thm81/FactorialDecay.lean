import ParetoPeeling.Steps.Thm81.ConeChainTail
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Geometric decay of factorial chain bounds above the natural scale. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A convenient consequence of Stirling's global lower bound. -/
theorem pow_div_exp_le_factorial (n : ℕ) (hn : 0 < n) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    all_goals nlinarith
  have hp : 0 ≤ ((n : ℝ) / Real.exp 1) ^ n := by positivity
  exact (le_mul_of_one_le_left hp hs).trans (Stirling.le_factorial_stirling n)

/-- A factorial tail is geometric once its parameter lies below the
factorial scale in every coordinate. -/
theorem factorial_tail_le_half_pow {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b ^ d)
    (hscale : 2 * Real.exp 1 * b ≤ n) :
    a ^ n / (n.factorial : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ n := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hbase : b ≤ ((n : ℝ) / Real.exp 1) * (1 / 2) := by
    have : 2 * b ≤ (n : ℝ) / Real.exp 1 := (le_div_iff₀ he).2 (by nlinarith)
    nlinarith
  have hp : b ^ n ≤ ((n : ℝ) / Real.exp 1) ^ n * (1 / 2 : ℝ) ^ n := by
    calc
      b ^ n ≤ (((n : ℝ) / Real.exp 1) * (1 / 2)) ^ n :=
        pow_le_pow_left₀ hb hbase n
      _ = _ := mul_pow _ _ _
  have hratio : b ^ n / (n.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
    apply (div_le_iff₀ hf).2
    have hfac := pow_div_exp_le_factorial n hn
    have hm := mul_le_mul_of_nonneg_right hfac (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity)
    nlinarith
  have hmain : a ^ n / (n.factorial : ℝ) ^ d ≤ (b ^ n / (n.factorial : ℝ)) ^ d := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      a ^ n ≤ (b ^ d) ^ n := pow_le_pow_left₀ ha hab n
      _ = (b ^ n) ^ d := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hpow : (b ^ n / (n.factorial : ℝ)) ^ d ≤ ((1 / 2 : ℝ) ^ n) ^ d :=
    pow_le_pow_left₀ (by positivity) hratio d
  have hlast : ((1 / 2 : ℝ) ^ n) ^ d ≤ (1 / 2 : ℝ) ^ n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    rw [pow_succ']
    have hh : ((1 / 2 : ℝ) ^ n) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by
      exact pow_le_one₀ (by norm_num) (by norm_num))
    nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]
  exact hmain.trans (hpow.trans hlast)

/-- Above a linear scale, the probability of a long signed-cone chain is
bounded by a geometric tail. -/
theorem poisson_volume_linf_chain_geometric_tail {d n : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) {b : ℝ} (hb : 0 ≤ b)
    (hbound : |(LinearMap.det (signedConeOrthantEquiv k s : Space d →ₗ[ℝ] Space d))⁻¹| *
      ∏ j, signedConeOrthantMap k s q j ≤ b ^ d)
    (hn : 0 < n) (hscale : 2 * Real.exp 1 * b ≤ n) :
    P.real {ω | (n : ℕ∞) ≤ coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)} ≤ (1 / 2 : ℝ) ^ n := by
  refine (poisson_volume_linf_chain_tail_le k s hX q hq).trans ?_
  apply factorial_tail_le_half_pow (Fin.pos_iff_nonempty.mpr ⟨k⟩) hn _ hb hbound hscale
  exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun j _ =>
    signedConeOrthantMap_nonneg k s hq j))

end ParetoPeeling.HigherDim
