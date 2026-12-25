import ParetoPeeling.Steps.Thm81.ExpectedConeShape

/-! Quantitative upper bounds for the expected cone-chain shape. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace ParetoPeeling.HigherDim

/-- A uniform geometric chain tail bounds its expected length at every scale. -/
theorem poisson_volume_linf_expected_chain_bound_of_tail {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (C : ℝ) (hC : 0 ≤ C)
    (htail : ∀ (t : ℝ) (n : ℕ), 0 ≤ t → 0 < n → C * t ≤ n →
      P.real {ω | (n : ℕ∞) ≤ coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))} ≤ (1 / 2 : ℝ) ^ n) :
    ∀ t : ℝ, 0 ≤ t →
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P) ≤ C * t + 3 := by
  intro t ht
  let B := coneInterval (linfCone k s) (t • q)
  let N : Ω → ℕ := fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat
  let m : ℕ := ⌈C * t⌉₊
  have hm : C * t ≤ (m : ℝ) := Nat.le_ceil _
  have hNt : AEMeasurable N P := poisson_volume_linf_chain_aemeasurable hX B
    (isClosed_coneInterval_linf k s (t • q)).measurableSet
    (isBounded_coneInterval_linf k s (t • q)) k s
  have htail' (j : ℕ) : P {ω | j + m < N ω} ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    let n := j + m + 1
    have hn : 0 < n := by dsimp [n]; omega
    have hscale : C * t ≤ n := by dsimp [n]; push_cast; linarith
    have hsub : {ω | j + m < N ω} ⊆ {ω | (n : ℕ∞) ≤
        coneLongestChain (linfCone k s) (X ω ∩ B)} := by
      intro ω hω
      change j + m < N ω at hω
      have hh : n ≤ N ω := by dsimp [n]; omega
      exact (ENat.coe_le_coe.mpr hh).trans (ENat.coe_toNat_le_self _)
    have hp : P.real {ω | j + m < N ω} ≤ (1 / 2 : ℝ) ^ j := by
      calc
        P.real {ω | j + m < N ω} ≤ P.real {ω | (n : ℕ∞) ≤
            coneLongestChain (linfCone k s) (X ω ∩ B)} := measureReal_mono hsub
        _ ≤ (1 / 2 : ℝ) ^ n := htail t n ht hn hscale
        _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [n]; omega)
    have hp' := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).2 hp
    have heq : ENNReal.ofReal ((1 / 2 : ℝ) ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [heq] at hp'
    exact hp' 
  have hint := lintegral_natCast_le_of_geometric_tail hNt m htail'
  have hreal : (∫ ω, (N ω : ℝ) ∂P) ≤ (m : ℝ) + 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => Nat.cast_nonneg (N ω)))
      (poisson_volume_linf_chain_integrable hX B
        (isClosed_coneInterval_linf k s (t • q)).measurableSet
        (isBounded_coneInterval_linf k s (t • q)) k s).aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
    have h := ENNReal.toReal_mono (show (m : ℝ≥0∞) + 2 ≠ ∞ by simp) hint
    simpa [ENNReal.toReal_add] using h
  have hceil : (m : ℝ) < C * t + 1 := Nat.ceil_lt_add_one (mul_nonneg hC ht)
  change (∫ ω, (N ω : ℝ) ∂P) ≤ C * t + 3
  linarith

/-- Any bound on the orthant-volume parameter controls the directional shape. -/
theorem expectedConeShape_le_of_orthant_volume_le_pow {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) (b : ℝ) (hb : 0 ≤ b)
    (hab : |(LinearMap.det (signedConeOrthantEquiv k s : Space d →ₗ[ℝ] Space d))⁻¹| *
      ∏ j, signedConeOrthantMap k s q j ≤ b ^ d) :
    expectedConeShape k s hX q ≤ 2 * Real.exp 1 * b := by
  let C := 2 * Real.exp 1 * b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htail : ∀ (t : ℝ) (n : ℕ), 0 ≤ t → 0 < n → C * t ≤ n →
      P.real {ω | (n : ℕ∞) ≤ coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))} ≤ (1 / 2 : ℝ) ^ n := by
    intro t n ht hn hscale
    refine poisson_volume_linf_chain_geometric_tail k s hX (t • q)
      (linfCone_smul_mem k s hq ht) (show 0 ≤ t * b by positivity) ?_ hn ?_
    · have hcoord (j : Fin d) : signedConeOrthantMap k s (t • q) j =
          t * signedConeOrthantMap k s q j := by
        simp only [signedConeOrthantMap, PiLp.smul_apply, smul_eq_mul]
        cases s <;> simp <;> split_ifs <;> ring
      simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      change _ * (t ^ d * _) ≤ (t * b) ^ d
      rw [mul_pow]
      nlinarith [pow_nonneg ht d]
    · dsimp [C] at hscale
      nlinarith
  have hmean := poisson_volume_linf_expected_chain_bound_of_tail k s hX q C hC htail
  have hlim : Tendsto (fun t : ℝ => C + 3 / t) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id) :
      Tendsto (fun t : ℝ => C + 3 / t) atTop (𝓝 (C + 0)))
  apply le_of_tendsto_of_tendsto (expectedConeShape_tendsto k s hX q hq) hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h := div_le_div_of_nonneg_right (hmean t ht.le) ht.le
  have ht0 : t ≠ 0 := ne_of_gt ht
  simpa [add_div, mul_div_cancel_right₀, ht0] using h

end ParetoPeeling.HigherDim
