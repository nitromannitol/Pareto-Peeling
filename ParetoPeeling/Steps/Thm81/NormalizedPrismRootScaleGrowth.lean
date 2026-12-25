import ParetoPeeling.Steps.Thm81.NormalizedPrismRootScaleGeometry

/-! Root-scale annular prism growth. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Root-scale prism annuli give a uniform positive lower bound for
rescaled heights on the corresponding central box. -/
theorem poisson_ae_eventually_rootScale_normalized_prism_lower {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) {U : Set (Space d)} (a : Space d)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {R q A B H E : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 < B) (hE : 0 ≤ E)
    (hH : 8 * E < H) (hinner : 8 * q < A * H)
    (houter : 2 * (A + B) * H < R)
    (hmean : Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
      |LinearMap.det (prismLinear i j δ)| * (2 * E) ^ d)
    (hU : ∀ z : Space d, (∀ k, |z k| < R) → a + prismLinear i j δ z ∈ U)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x : Space d, (∀ k, |x k| ≤ q) →
        B / 8 ≤ rescaledHeight linfNorm n (Y n ω) (a + prismLinear i j δ x) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have h := poisson_ae_eventually_rescaled_prism_annular_lower i j hji Y U
    (fun n => ⌊A * (n : ℝ) ^ (1 / (d : ℝ))⌋₊)
    (fun n => ⌊B * (n : ℝ) ^ (1 / (d : ℝ))⌋₊) a δ hδ hδ1 q hq.le
    (fun n => H / (n : ℝ) ^ (1 / (d : ℝ)))
    (fun n => E / (n : ℝ) ^ (1 / (d : ℝ))) (half_pos hB) hY
    (eventually_rootScale_normalized_prism_shell_geometry i j hji δ a hq hA hB.le hE
      hH hinner houter hmean hU)
    (eventually_floor_power_ge hB (one_div_pos.mpr hd))
  filter_upwards [h] with ω hω
  filter_upwards [hω] with n hn hf x hx
  have hh := hn hf x hx
  linarith

end ParetoPeeling.HigherDim
