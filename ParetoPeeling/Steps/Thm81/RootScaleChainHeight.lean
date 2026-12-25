import ParetoPeeling.Steps.Thm81.RectangleChainHeight
import ParetoPeeling.Steps.Thm81.RootScaleShell

/-! Root-scale bounds for coordinatewise Poisson chains. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace ParetoPeeling.HigherDim

/-- A sufficiently large multiple of the root scale satisfies the
dimensionless intensity condition for the factorial chain estimate. -/
theorem eventually_rootScale_chain_intensity {d : ℕ} (hd : 0 < d)
    (q : Space d) (hq : ∀ j, 0 ≤ q j) {K : ℝ} (hK : 0 < K)
    (hlarge : (∏ j, q j) * (2 * Real.exp 1 / K) ^ d ≤ Real.exp (-1)) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * ∏ j, q j) *
        (Real.exp 1 / (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℝ)) ^ d ≤ Real.exp (-1) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hα : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd'
  filter_upwards [eventually_floor_power_ge hK hα, eventually_ge_atTop 1] with n hm hn
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hp : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast hn') _
  have hm' : 0 < (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℝ) :=
    (mul_pos (half_pos hK) hp).trans_le hm
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hratio : Real.exp 1 / (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℝ) ≤
      (2 * (Real.exp 1 / K)) / (n : ℝ) ^ (1 / (d : ℝ)) := by
    apply (div_le_div_iff₀ hm' hp).2
    field_simp
    ring_nf at hm ⊢
    nlinarith [hm]
  have hpow := pow_le_pow_left₀ (div_nonneg he.le hm'.le) hratio d
  have hv : 0 ≤ (∏ j, q j) := Finset.prod_nonneg fun j _ => hq j
  have hmean := rootScale_cell_mean hd hn' (Real.exp 1 / K)
  calc
    _ ≤ ((n : ℝ) * ∏ j, q j) *
        ((2 * (Real.exp 1 / K)) / (n : ℝ) ^ (1 / (d : ℝ))) ^ d :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) hv)
    _ = (∏ j, q j) * ((n : ℝ) *
        ((2 * (Real.exp 1 / K)) / (n : ℝ) ^ (1 / (d : ℝ))) ^ d) := by ring
    _ = (∏ j, q j) * (2 * Real.exp 1 / K) ^ d := by
      have hid : 2 * (Real.exp 1 / K) / (n : ℝ) ^ (1 / (d : ℝ)) =
          2 * (Real.exp 1 / K / (n : ℝ) ^ (1 / (d : ℝ))) := by ring
      rw [hid, hmean]
      congr 1
      ring
    _ ≤ _ := hlarge

/-- Every fixed rectangle admits a constant large enough for the
root-scale chain estimate. -/
theorem exists_rootScale_chain_constant {d : ℕ} (hd : 0 < d) (q : Space d) :
    ∃ K : ℝ, 0 < K ∧
      (∏ j, q j) * (2 * Real.exp 1 / K) ^ d ≤ Real.exp (-1) := by
  have hlim : Tendsto (fun n : ℕ =>
      (∏ j, q j) * (2 * Real.exp 1 / (n : ℝ)) ^ d) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.exp 1)).pow d
    simpa [Nat.ne_of_gt hd] using h.const_mul (∏ j, q j)
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  obtain ⟨n, hn, hb⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (eventually_lt_nhds he))).exists
  exact ⟨n, by exact_mod_cast hn, hb.le⟩

/-- A sufficiently large root-scale threshold eventually bounds the
coordinatewise chain height of every restricted Poisson sample. -/
theorem poisson_ae_eventually_rootScale_rectangle_chainHeight_lt {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (a q : Space d)
    (hq : ∀ j, 0 ≤ q j) {K : ℝ} (hK : 0 < K)
    (hlarge : (∏ j, q j) * (2 * Real.exp 1 / K) ^ d ≤ Real.exp (-1))
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' (Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hα : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd'
  apply poisson_ae_eventually_translated_rectangle_chainHeight_lt hd Y U id
    (fun n => ⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊) a q hq (half_pos hK) hα hY
  · filter_upwards [eventually_floor_power_ge hK hα, eventually_ge_atTop 1] with n hn hp
    have hpos : 0 < (K / 2) * (n : ℝ) ^ (1 / (d : ℝ)) := by positivity
    exact ⟨by exact_mod_cast hpos.trans_le hn, hn⟩
  · exact eventually_rootScale_chain_intensity hd q hq hK hlarge

/-- Each fixed rectangle has an almost-sure eventual root-scale bound. -/
theorem poisson_exists_ae_eventually_rootScale_rectangle_chainHeight_lt {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (a q : Space d)
    (hq : ∀ j, 0 ≤ q j)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' (Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  obtain ⟨K, hK, hlarge⟩ := exists_rootScale_chain_constant hd q
  exact ⟨K, hK, poisson_ae_eventually_rootScale_rectangle_chainHeight_lt hd Y U a q hq
    hK hlarge hY⟩

end ParetoPeeling.HigherDim
