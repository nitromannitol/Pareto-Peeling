import ParetoPeeling.Steps.Thm81.PoissonIntensityConcentration

/-! Deviation bounds for Poisson chain heights around a median. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Upper deviations of the chain height from an integer median. -/
theorem poisson_intensity_chain_upper_deviation
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (U : Set (Space d)) (n : ℕ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (m k : ℕ) (hk : 0 < k)
    (hmedian : 1 / 2 ≤ P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ m}) :
    P.real {ω | m + k ≤ ((X ω ∩ D).chainHeight r).toNat} ≤
      2 * Real.exp (-((k : ℝ)^2) / (4 * ((m : ℝ) + k))) := by
  have h := poisson_intensity_chain_upper_tail_of_median hTal U n hX D hD hb r hr
    (m + k) m (by omega) (by omega) hmedian
  simpa only [Nat.cast_add, add_sub_cancel_left] using h

/-- Lower deviations of the chain height from a positive integer median. -/
theorem poisson_intensity_chain_lower_deviation
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (U : Set (Space d)) (n : ℕ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (m k : ℕ) (hm : 0 < m) (hkm : k ≤ m)
    (hmedian : 1 / 2 ≤ P.real {ω | m ≤ ((X ω ∩ D).chainHeight r).toNat}) :
    P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ m - k} ≤
      2 * Real.exp (-((k : ℝ)^2) / (4 * m)) := by
  have h := poisson_intensity_chain_lower_tail_of_median hTal U n hX D hD hb r hr
    m (m - k) hm (Nat.sub_le _ _) hmedian
  rw [Nat.cast_sub hkm] at h
  simpa only [sub_sub_cancel] using h

/-- For deviations at least as large as the median, the upper tail is
bounded by an exponential with a linear exponent. -/
theorem poisson_intensity_chain_upper_deviation_linear
    (hTal : TalagrandProductConcentrationInput) {d : ℕ} [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (U : Set (Space d)) (n : ℕ)
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (D : Set (Space d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (r : Space d → Space d → Prop)
    (hr : MeasurableSet {p : Space d × Space d | r p.1 p.2})
    (m k : ℕ) (hk : 0 < k) (hmk : m ≤ k)
    (hmedian : 1 / 2 ≤ P.real {ω | ((X ω ∩ D).chainHeight r).toNat ≤ m}) :
    P.real {ω | m + k ≤ ((X ω ∩ D).chainHeight r).toNat} ≤
      2 * Real.exp (-(k : ℝ) / 8) := by
  have h := poisson_intensity_chain_upper_deviation hTal U n hX D hD hb r hr m k hk hmedian
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hden : 0 < 4 * ((m : ℝ) + k) := by positivity
  have hexp : -((k : ℝ)^2) / (4 * ((m : ℝ) + k)) ≤ -(k : ℝ) / 8 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))

end ParetoPeeling.HigherDim
