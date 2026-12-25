import ParetoPeeling.Steps.Thm81.GeometricTailMean

/-! Linear expected length of signed-cone Poisson chains. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Along each signed-cone direction, the expected longest-chain length has
at most linear growth. -/
theorem poisson_volume_linf_expected_chain_linear_bound {d : ℕ} (k : Fin d) (s : Bool)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (hX : IsPoissonPointProcess P X volume)
    (q : Space d) (hq : q ∈ linfCone k s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P) ≤ C * t + 3 := by
  obtain ⟨C, hC, htail⟩ := poisson_volume_linf_scaled_chain_geometric_tail k s hX q hq
  refine ⟨C, hC, ?_⟩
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
  have hceil : (m : ℝ) < C * t + 1 := Nat.ceil_lt_add_one (mul_nonneg hC.le ht)
  change (∫ ω, (N ω : ℝ) ∂P) ≤ C * t + 3
  linarith

/-- The normalized expected chain lengths are bounded above in every cone direction. -/
theorem poisson_volume_linf_expected_chain_normalized_bddAbove {d : ℕ}
    (k : Fin d) (s : Bool) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X volume) (q : Space d) (hq : q ∈ linfCone k s) :
    BddAbove (Set.range fun n : ℕ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) ((n : ℝ) • q))).toNat : ℝ) ∂P) / n) := by
  obtain ⟨C, hC, hbound⟩ := poisson_volume_linf_expected_chain_linear_bound k s hX q hq
  refine ⟨C + 3, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero, div_zero]
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hpos : (0 : ℝ) < n := by linarith
    apply (div_le_iff₀ hpos).2
    have h := hbound n (by positivity)
    nlinarith

/-- The expected normalized signed-cone chain length has a directional limit. -/
theorem poisson_volume_linf_expected_chain_real_limit_unconditional {d : ℕ}
    (k : Fin d) (s : Bool) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X volume) (q : Space d) (hq : q ∈ linfCone k s) :
    ∃ L : ℝ, Filter.Tendsto (fun t : ℝ =>
      (∫ ω, ((coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat : ℝ) ∂P) / t)
      Filter.atTop (nhds L) :=
  poisson_volume_linf_expected_chain_real_limit hX k s q hq
    (poisson_volume_linf_expected_chain_normalized_bddAbove k s hX q hq)

end ParetoPeeling.HigherDim
