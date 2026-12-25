import ParetoPeeling.Steps.Thm81.QuantitativePrismGrowth
import ParetoPeeling.Steps.Thm81.RescaledPeelShift
import ParetoPeeling.Steps.Thm81.PrismQuantitativeMean

/-! Quantitative lower growth in a normalized thin prism. -/

open Set Filter MeasureTheory ProbabilityTheory

namespace ParetoPeeling.HigherDim

/-- A prism of normalized radius `R` and thin scale `δ` adds rescaled height proportional to `R * δ^(1/d)` to any baseline on a central box. -/
theorem poisson_ae_eventually_quantitative_prism_baseline {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Set (Space d))
    {U : Set (Space d)} (a : Space d) {δ R E₀ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R) (hE₀ : 0 < E₀)
    (hmean : Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
      |LinearMap.det (prismLinear i j 1)| * (2 * E₀) ^ d)
    (hU : ∀ z : Space d, (∀ k, |z k| < R) → a + prismLinear i j δ z ∈ U)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (Z : Set (Space d)) (k : ℕ),
      Z.Finite → Y n ω ⊆ Z →
      (∀ z ∈ Y n ω, (k : ℝ) ≤ heightReal linfNorm Z z) →
      ∀ x : Space d, (∀ l, |x l| ≤ R / 256) →
        ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) +
          R * δ ^ (1 / (d : ℝ)) / (1152 * E₀) ≤
          rescaledHeight linfNorm n Z (a + prismLinear i j δ x) := by
  filter_upwards [poisson_ae_eventually_quantitative_prism_lower i j hji Y a
    hδ hδ1 hR hE₀ hmean hU hY] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hnpos Z k hfin hsub hlevel x hx
  have hsmall := hn (hfin.subset hsub) x hx
  have hc : 0 < R * δ ^ (1 / (d : ℝ)) / (1152 * E₀) := by
    positivity
  have hpos : 0 < rescaledHeight linfNorm n (Y n ω) (a + prismLinear i j δ x) :=
    hc.trans_le hsmall
  have hshift := rescaledHeight_ge_add_of_subcloud i hnpos hfin hsub hlevel hpos
  linarith

end ParetoPeeling.HigherDim
