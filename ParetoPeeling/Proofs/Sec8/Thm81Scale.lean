import ParetoPeeling.Proofs.Sec8.Thm81CellsConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A cube-root scale for occupied prism cells. -/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ParetoPeeling.Thm81

noncomputable section

/-- The reciprocal prism-cell scale for intensity `n` in the thin domain. -/
def prismScaleParameter (δ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * δ / 512) ^ (1 / (3 : ℝ))

/-- The physical scale of the normalized prism cells. -/
def prismScale (δ : ℝ) (n : ℕ) : ℝ := (prismScaleParameter δ n)⁻¹

/-- The number of shells used at a given intensity. -/
def prismShellCount (δ : ℝ) (n : ℕ) : ℕ := ⌊prismScaleParameter δ n / 4⌋₊

lemma prismScaleParameter_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    0 ≤ prismScaleParameter δ n := by
  unfold prismScaleParameter
  positivity

lemma prismScaleParameter_pos {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    0 < prismScaleParameter δ n := by
  unfold prismScaleParameter
  positivity

lemma prismScaleParameter_cube {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    prismScaleParameter δ n ^ 3 = (n : ℝ) * δ / 512 := by
  unfold prismScaleParameter
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) * δ / 512)]
  norm_num

lemma tendsto_prismScaleParameter_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (prismScaleParameter δ) atTop atTop := by
  change Tendsto (fun n : ℕ => ((n : ℝ) * δ / 512) ^ (1 / (3 : ℝ))) atTop atTop
  have hc : 0 < δ / 512 := by positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (δ / 512)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hc
  simpa [prismScaleParameter, Function.comp_def, div_eq_mul_inv, mul_assoc] using
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp ht

lemma tendsto_prismShellCount_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (prismShellCount δ) atTop atTop := by
  change Tendsto (fun n : ℕ => ⌊prismScaleParameter δ n / 4⌋₊) atTop atTop
  have ht := (tendsto_prismScaleParameter_atTop hδ).atTop_mul_const
    (by norm_num : (0 : ℝ) < 1 / 4)
  simpa [prismShellCount, Function.comp_def, div_eq_mul_inv] using tendsto_nat_floor_atTop.comp ht

/-- The cube-root parameter separates into its intensity and width factors. -/
lemma prismScaleParameter_factor {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    8 * prismScaleParameter δ n =
      (n : ℝ) ^ (1 / (3 : ℝ)) * δ ^ (1 / (3 : ℝ)) := by
  have hcuberoot (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / (3 : ℝ))) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hcube : (8 * prismScaleParameter δ n) ^ 3 =
      ((n : ℝ) ^ (1 / (3 : ℝ)) * δ ^ (1 / (3 : ℝ))) ^ 3 := by
    rw [mul_pow, mul_pow, prismScaleParameter_cube hδ n,
      hcuberoot (n : ℝ) (Nat.cast_nonneg n), hcuberoot δ hδ]
    ring
  exact (pow_left_inj₀ (mul_nonneg (by norm_num) (prismScaleParameter_nonneg hδ n))
    (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 hcube

/-- The selected cells have mean exactly four whenever their scale is positive. -/
lemma prismScale_mean {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (δ * prismScale δ n ^ 3 / 2) * (2 * (1 / 8 : ℝ)) ^ 3 = 4 := by
  have ht : 0 < prismScaleParameter δ n := prismScaleParameter_pos hδ hn
  have hc := prismScaleParameter_cube hδ.le n
  unfold prismScale
  rw [inv_pow]
  field_simp
  nlinarith

/-- All selected cells fit in the thin domain once the reciprocal scale is at least one. -/
lemma prismScale_fit (δ : ℝ) (n ℓ : ℕ)
    (ht : 1 ≤ prismScaleParameter δ n) (hℓ : ℓ < prismShellCount δ n) :
    prismScale δ n * (2 * ((ℓ : ℝ) + 1) + (1 / 8 : ℝ)) < 1 := by
  have hm : (prismShellCount δ n : ℝ) ≤ prismScaleParameter δ n / 4 :=
    Nat.floor_le (by positivity)
  have hℓ' : (ℓ : ℝ) + 1 ≤ prismShellCount δ n := by exact_mod_cast hℓ
  have hp : 0 < prismScaleParameter δ n := by linarith
  unfold prismScale
  rw [inv_mul_eq_div, div_lt_one hp]
  linarith

/-- For large scales the shell count is bounded below by one eighth of the
reciprocal physical scale. -/
lemma prismShellCount_lower {δ : ℝ} (n : ℕ)
    (ht : 8 ≤ prismScaleParameter δ n) :
    prismScaleParameter δ n / 8 ≤ (prismShellCount δ n : ℝ) := by
  have hm := Nat.lt_floor_add_one (prismScaleParameter δ n / 4)
  change prismScaleParameter δ n / 4 < (prismShellCount δ n : ℝ) + 1 at hm
  linarith


/-- The selected shell count has the expected cube-root lower bound. -/
lemma prismShellCount_lower_factor {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (ht : 8 ≤ prismScaleParameter δ n) :
    (n : ℝ) ^ (1 / (3 : ℝ)) * δ ^ (1 / (3 : ℝ)) / 64 ≤
      (prismShellCount δ n : ℝ) := by
  have h := prismShellCount_lower n ht
  rw [← prismScaleParameter_factor hδ n]
  linarith

/-- The selected cells satisfy the concentration estimate at every sufficiently
large intensity. -/
theorem poisson3_measure_few_scaled_prism_levels_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) {Y : Ω → Set Space3} {n : ℕ} (hn : 0 < n)
    (hY : HigherDim.IsPoissonPointProcess P Y (HigherDim.poissonIntensity (thinDomain δ) n))
    (ht : 1 ≤ prismScaleParameter δ n) (G : Ω → Finset ℕ)
    (hG : ∀ ω, ∀ ℓ < prismShellCount δ n,
      (∀ c, (Y ω ∩ prismCell δ (prismScale δ n) (1 / 8) ℓ c).Nonempty) → ℓ ∈ G ω) :
    P {ω | ¬ ((prismShellCount δ n : ℝ) ≤ 4 * (G ω).card)} ≤
      ENNReal.ofReal (Real.exp (-((prismShellCount δ n : ℝ) / 64))) := by
  apply poisson3_measure_few_good_prism_levels_le (ε := (1 / 8 : ℝ))
    (h := prismScale δ n) hδ
    (inv_pos.mpr (prismScaleParameter_pos hδ hn)) (by norm_num) (by norm_num)
    n (prismShellCount δ n) hY
  · exact fun ℓ hℓ => prismScale_fit δ n ℓ ht hℓ
  · exact le_of_eq (prismScale_mean hδ hn).symm
  · exact hG

end

end ParetoPeeling.Thm81
