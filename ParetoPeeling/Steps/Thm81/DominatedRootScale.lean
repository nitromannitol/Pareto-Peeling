import ParetoPeeling.Steps.Thm81.DominatedChainBorelCantelli
import ParetoPeeling.Steps.Thm81.RootScaleChainHeight

/-! Root-scale bounds for clouds with dominated intensity. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Homogeneous domination by a fixed multiple of the sample size gives
an almost-sure root-scale chain-height bound on each fixed rectangle. -/
theorem poisson_exists_ae_dominated_rootScale_chainHeight_lt {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (μ : ℕ → Measure (Space d))
    (C : ℝ) (hC : 0 ≤ C) (a q : Space d) (hq : ∀ j, 0 ≤ q j)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (μ n) ∧
      μ n ≤ ENNReal.ofReal ((n : ℝ) * C) • volume) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' (Y n ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  let V : ℝ := C * ∏ j, q j
  have hV : 0 ≤ V := mul_nonneg hC (Finset.prod_nonneg fun j _ => hq j)
  let Q : Space d := WithLp.toLp 2 (fun _ => 1 + V)
  have hQ : ∀ j, 0 ≤ Q j := by intro j; change 0 ≤ 1 + V; linarith
  have hprod : V ≤ ∏ j, Q j := by
    have ht : 1 ≤ 1 + V := by linarith
    have hp := le_self_pow₀ ht (Nat.ne_of_gt hd)
    have he : (∏ j, Q j) = (1 + V) ^ d := by simp [Q]
    rw [he]
    linarith
  obtain ⟨K, hK, hlarge⟩ := exists_rootScale_chain_constant hd Q
  refine ⟨K, hK, ?_⟩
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
  · filter_upwards [eventually_rootScale_chain_intensity hd Q hQ hK hlarge] with n hn
    apply (le_trans ?_ hn)
    have hm : ((n : ℝ) * C * ∏ j, q j) ≤ (n : ℝ) * ∏ j, Q j := by
      simpa only [V, mul_assoc] using mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n)
    exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- Invertible linear images of restricted Poisson clouds have an
almost-sure root-scale chain-height bound on each fixed rectangle. -/
theorem poisson_exists_ae_linearImage_rootScale_chainHeight_lt {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d))
    (A : Space d ≃ₗ[ℝ] Space d) (a q : Space d) (hq : ∀ j, 0 ≤ q j)
    (hY : ∀ n, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (WithLp.ofLp '' ((A '' Y n ω) ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)})).chainHeight
        (· ≤ ·) < (⌊K * (n : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℕ∞) := by
  classical
  let C : ℝ := |(LinearMap.det (A : Space d →ₗ[ℝ] Space d))⁻¹|
  have hp : ∀ n, ∃ ν : Measure (Space d),
      IsPoissonPointProcess P (fun ω => A '' Y n ω) ν ∧
        ν ≤ ENNReal.ofReal ((n : ℝ) * C) • volume := by
    intro n
    exact poisson_map_linearEquiv_dominated (n : ℝ) (Nat.cast_nonneg n) (hY n)
      (poissonIntensity_le_homogeneous U n) A
  let μ : ℕ → Measure (Space d) := fun n => Classical.choose (hp n)
  have hμ : ∀ n, IsPoissonPointProcess P (fun ω => A '' Y n ω) (μ n) ∧
      μ n ≤ ENNReal.ofReal ((n : ℝ) * C) • volume := fun n => Classical.choose_spec (hp n)
  apply poisson_exists_ae_dominated_rootScale_chainHeight_lt hd (fun n ω => A '' Y n ω)
    μ C (abs_nonneg _) a q hq
  exact Filter.Eventually.of_forall hμ

end ParetoPeeling.HigherDim
