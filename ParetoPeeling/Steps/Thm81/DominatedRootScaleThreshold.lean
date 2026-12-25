import ParetoPeeling.Steps.Thm81.DominatedRootScale

/-! Explicit root-scale thresholds for dominated Poisson chains. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace ParetoPeeling.HigherDim

/-- A root-scale threshold controls a given nonnegative intensity-volume product. -/
theorem eventually_rootScale_chain_intensity_of_volume {d : ℕ} (hd : 0 < d)
    (V : ℝ) (hV : 0 ≤ V) {K : ℝ} (hK : 0 < K)
    (hlarge : V * (2 * Real.exp 1 / K) ^ d ≤ Real.exp (-1)) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * V) *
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
  have hmean := rootScale_cell_mean hd hn' (Real.exp 1 / K)
  calc
    _ ≤ ((n : ℝ) * V) *
        ((2 * (Real.exp 1 / K)) / (n : ℝ) ^ (1 / (d : ℝ))) ^ d :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) hV)
    _ = V * ((n : ℝ) *
        ((2 * (Real.exp 1 / K)) / (n : ℝ) ^ (1 / (d : ℝ))) ^ d) := by ring
    _ = V * (2 * Real.exp 1 / K) ^ d := by
      have hid : 2 * (Real.exp 1 / K) / (n : ℝ) ^ (1 / (d : ℝ)) =
          2 * (Real.exp 1 / K / (n : ℝ) ^ (1 / (d : ℝ))) := by ring
      rw [hid, hmean]
      congr 1
      ring
    _ ≤ _ := hlarge

/-- A threshold satisfying the volume condition bounds chains in each fixed
rectangle for homogeneously dominated Poisson intensities. -/
theorem poisson_ae_dominated_rootScale_chainHeight_lt_of_volume {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (μ : ℕ → Measure (Space d))
    (C : ℝ) (hC : 0 ≤ C) (a q : Space d) (hq : ∀ j, 0 ≤ q j)
    {K : ℝ} (hK : 0 < K)
    (hlarge : (C * ∏ j, q j) * (2 * Real.exp 1 / K) ^ d ≤ Real.exp (-1))
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (μ n) ∧
      μ n ≤ ENNReal.ofReal ((n : ℝ) * C) • volume) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' (Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hα : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd'
  apply poisson_ae_eventually_dominated_rectangle_chainHeight_lt hd Y μ
    (fun n => (n : ℝ) * C) (fun n => ⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊)
    a q hq (half_pos hK) hα
  · filter_upwards [hY] with n hn
    exact ⟨hn.1, mul_nonneg (Nat.cast_nonneg _) hC, hn.2⟩
  · filter_upwards [eventually_floor_power_ge hK hα, eventually_ge_atTop 1] with n hn hp
    have hpos : 0 < (K / 2) * (n : ℝ) ^ (1 / (d : ℝ)) := by positivity
    exact ⟨by exact_mod_cast hpos.trans_le hn, hn⟩
  · have hV : 0 ≤ C * ∏ j, q j := mul_nonneg hC (Finset.prod_nonneg fun j _ => hq j)
    filter_upwards [eventually_rootScale_chain_intensity_of_volume hd (C * ∏ j, q j) hV hK hlarge] with n hn
    simpa only [mul_assoc] using hn

/-- Linear images retain the explicit volume-dependent chain threshold. -/
theorem poisson_ae_linearImage_rootScale_chainHeight_lt_of_volume {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d))
    (A : Space d ≃ₗ[ℝ] Space d) (a q : Space d) (hq : ∀ j, 0 ≤ q j)
    {K : ℝ} (hK : 0 < K)
    (hlarge : (|(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹| * ∏ j, q j) *
      (2 * Real.exp 1 / K) ^ d ≤ Real.exp (-1))
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' ((A '' Y n ω) ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  classical
  let C : ℝ := |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|
  have hp : ∀ᶠ n in atTop, ∃ ν : Measure (Space d),
      IsPoissonPointProcess P (fun ω => A '' Y n ω) ν ∧
        ν ≤ ENNReal.ofReal ((n : ℝ) * C) • volume := by
    filter_upwards [hY] with n hn
    exact poisson_map_linearEquiv_dominated (n : ℝ) (Nat.cast_nonneg n) hn
      (poissonIntensity_le_homogeneous U n) A
  let μ : ℕ → Measure (Space d) := fun n => if h : ∃ ν : Measure (Space d),
      IsPoissonPointProcess P (fun ω => A '' Y n ω) ν ∧
        ν ≤ ENNReal.ofReal ((n : ℝ) * C) • volume then Classical.choose h else 0
  apply poisson_ae_dominated_rootScale_chainHeight_lt_of_volume hd (fun n ω => A '' Y n ω)
    μ C (abs_nonneg _) a q hq hK hlarge
  filter_upwards [hp] with n hn
  simpa only [μ, dif_pos hn] using Classical.choose_spec hn

end ParetoPeeling.HigherDim
