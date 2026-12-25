import ParetoPeeling.Steps.Thm81.AnnularShellAllIndices
import ParetoPeeling.Steps.Thm81.FiniteCloudEvent

/-! Rescaled annular shell growth. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Taking the integer part of a positive multiple of a positive power
preserves a positive multiple of that power eventually. -/
theorem eventually_floor_power_ge {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop,
      (c / 2) * (n : ℝ) ^ α ≤ (⌊c * (n : ℝ) ^ α⌋₊ : ℝ) := by
  have ht : Tendsto (fun n : ℕ => c * (n : ℝ) ^ α) atTop atTop :=
    (Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop))
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
  have hf := Nat.lt_floor_add_one (c * (n : ℝ) ^ α)
  nlinarith

/-- Root-scale cells have an intensity independent of the sample size. -/
theorem rootScale_cell_mean {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (E : ℝ) :
    (n : ℝ) * (2 * (E / (n : ℝ) ^ (1 / (d : ℝ)))) ^ d = (2 * E) ^ d := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hr : ((n : ℝ) ^ (1 / (d : ℝ))) ^ d = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    simp [hd0]
  have hp : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hn0 _
  rw [show 2 * (E / (n : ℝ) ^ (1 / (d : ℝ))) =
    (2 * E) / (n : ℝ) ^ (1 / (d : ℝ)) by ring, div_pow, hr]
  field_simp

/-- The all-index annular growth bound yields a positive uniform lower bound
for the rescaled heights on the query box. -/
theorem poisson_ae_eventually_rescaled_annular_lower {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (r m : ℕ → ℕ)
    (a : Space d) (q : ℝ) (h ε : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n))
    (hgeom : ∀ᶠ n in atTop, 0 < h n ∧ 0 ≤ ε n ∧ 4 * ε n < h n ∧ ε n ≤ q ∧
      4 * q < ((r n : ℝ) + 1) * h n ∧
      (∀ ℓ < m n, ∀ j s z, z ∈ isotropicShellCell (h n) (ε n) (r n + ℓ) j s → a + z ∈ U) ∧
      Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (n : ℝ) * (2 * ε n) ^ d)
    (hcount : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / (d : ℝ)) ≤ (m n : ℝ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x : Space d, (∀ j, |(x - a) j| ≤ q) →
        c / 4 ≤ rescaledHeight linfNorm n (Y n ω) x := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have ha : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd
  filter_upwards [poisson_ae_eventually_annular_height_lower_of_power i Y U id r m a q h ε
    hc ha hY hgeom hcount] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1, hcount] with n hn hnpos hcnt
  intro hf x hx
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hnpos)
  have hp : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hnr _
  have hh := hn hf x hx
  rw [rescaledHeight, Real.rpow_neg hnr.le]
  have hb : c / 4 ≤ ((n : ℝ) ^ (1 / (d : ℝ)))⁻¹ * ((m n : ℝ) / 4) := by
    apply (le_div_iff₀ hp).2 at hcnt
    calc
      c / 4 ≤ ((m n : ℝ) / ((n : ℝ) ^ (1 / (d : ℝ)))) / 4 :=
        div_le_div_of_nonneg_right hcnt (by norm_num)
      _ = _ := by ring
  exact hb.trans (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le))

end ParetoPeeling.HigherDim
