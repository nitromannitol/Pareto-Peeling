import ParetoPeeling.Steps.Sec3.PoissonChainDeviation

/-! # Complete convergence from mean asymptotics

Exponential chain-height deviations and a summability condition on the
intensity sequence imply complete convergence to the mean limit.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The summability condition in Calder's theorem forces the square-root
intensities to tend to infinity. -/
theorem tendsto_sqrt_of_summable_exp (t : ℕ → ℝ)
    (hsum : Summable (fun n => Real.exp (-Real.sqrt (t n)))) :
    Tendsto (fun n => Real.sqrt (t n)) atTop atTop := by
  have hz : Tendsto (fun n => Real.exp (-Real.sqrt (t n))) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  apply tendsto_atTop.mpr
  intro R
  have h := hz.eventually (Iio_mem_nhds (Real.exp_pos (-R)))
  filter_upwards [h] with n hn
  have h' : -Real.sqrt (t n) < -R := Real.exp_lt_exp.mp hn
  linarith

/-- Complete convergence follows from the normalized mean asymptotic and the
stretched-exponential summability of the intensities. -/
theorem poisson_real_intensity_chain_complete_of_mean
    {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Set (Space d)) (U : Set (Space d))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (hsum : ∀ c : ℝ, 0 < c → Summable (fun n => Real.exp (-(c * Real.sqrt (t n)))))
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (((volume : Measure (Space d)).restrict U).withDensity (fun _ => ENNReal.ofReal (t n))))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (g : ℝ) (hg : 0 < g)
    (hmean : Tendsto (fun n =>
      (∫ ω, ((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) ∂P) / Real.sqrt (t n))
      atTop (𝓝 g)) :
    ∀ ε : ℝ, 0 < ε →
      ∑' n, P {ω | ε < |((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) /
        Real.sqrt (t n) - g|} ≠ ∞ := by
  intro ε hε
  obtain ⟨T₀, hT₀, hdev⟩ := poisson_real_intensity_chain_deviation_of_mean g ε hg hε
  have hscale : Tendsto (fun n => Real.sqrt (t n)) atTop atTop := by
    apply tendsto_sqrt_of_summable_exp t
    simpa only [one_mul] using hsum 1 zero_lt_one
  have hlarge : ∀ᶠ n in atTop, T₀ ≤ Real.sqrt (t n) := hscale.eventually_ge_atTop T₀
  have hclose : ∀ᶠ n in atTop,
      |(∫ ω, ((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) ∂P) - Real.sqrt (t n) * g| <
        ε / 8 * Real.sqrt (t n) := by
    have he := hmean.eventually (Metric.ball_mem_nhds g (show 0 < ε / 8 by positivity))
    filter_upwards [he] with n hn
    rw [Real.dist_eq] at hn
    have hT : 0 < Real.sqrt (t n) := Real.sqrt_pos.2 (ht n)
    have heq : (∫ ω, ((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) ∂P) -
        Real.sqrt (t n) * g = Real.sqrt (t n) *
          ((∫ ω, ((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) ∂P) /
            Real.sqrt (t n) - g) := by field_simp
    rw [heq, abs_mul, abs_of_pos hT]
    nlinarith [mul_lt_mul_of_pos_left hn hT]
  let c := ε ^ 2 / (16 * (2 * (g + ε) + ε))
  have hc : 0 < c := by
    dsimp [c]
    apply div_pos (by positivity)
    linarith
  let E : ℕ → Set Ω := fun n => {ω | ε < |((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) / Real.sqrt (t n) - g|}
  have hbound : ∀ᶠ n in atTop, P.real (E n) ≤ 4 * Real.exp (-(c * Real.sqrt (t n))) := by
    filter_upwards [hlarge, hclose] with n hn hnm
    have hT : 0 < Real.sqrt (t n) := Real.sqrt_pos.2 (ht n)
    have hd := hdev (Real.sqrt (t n)) hn P (X n) U (t n) (hX n) D hD hb r hr hnm
    have hset : E n = {ω | ε * Real.sqrt (t n) < |((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) - Real.sqrt (t n) * g|} := by
      ext ω
      change ε < |((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) /
        Real.sqrt (t n) - g| ↔ ε * Real.sqrt (t n) < |(((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) - Real.sqrt (t n) * g)|
      have heq : ((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) /
          Real.sqrt (t n) - g = (Real.sqrt (t n))⁻¹ *
          (((((X n ω ∩ D).chainHeight r).toNat : ℕ) : ℝ) - Real.sqrt (t n) * g) := by
        field_simp
      rw [heq, lt_abs_inv_mul_iff hT]
    rw [hset]
    exact hd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  have hbase : Summable (fun n => 4 * Real.exp (-(c * Real.sqrt (t n)))) := (hsum c hc).mul_left 4
  have hshift : Summable (fun n => P.real (E (n + N))) := by
    refine Summable.of_nonneg_of_le (fun n => measureReal_nonneg) ?_
      ((summable_nat_add_iff N).2 hbase)
    intro n
    exact hN (n + N) (by omega)
  have hreal : Summable (fun n => P.real (E n)) := (summable_nat_add_iff N).1 hshift
  have hfin := hreal.tsum_ofReal_ne_top
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using hfin

end ParetoPeeling.HigherDim
