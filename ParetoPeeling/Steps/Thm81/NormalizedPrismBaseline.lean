import ParetoPeeling.Steps.Thm81.NormalizedPrismRootScaleGrowth
import ParetoPeeling.Steps.Thm81.RescaledPeelShift

/-! Root-scale annular prism growth. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Root-scale prism growth adds to any integer height baseline throughout
the corresponding central box. -/
theorem poisson_ae_eventually_rootScale_normalized_prism_baseline {d : ℕ} (i j : Fin d) (hji : j ≠ i)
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
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (Z : Set (Space d)) (k : ℕ),
      Z.Finite → Y n ω ⊆ Z →
      (∀ z ∈ Y n ω, (k : ℝ) ≤ heightReal linfNorm Z z) →
      ∀ x : Space d, (∀ l, |x l| ≤ q) →
        ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) + B / 8 ≤
          rescaledHeight linfNorm n Z (a + prismLinear i j δ x) := by
  filter_upwards [poisson_ae_eventually_rootScale_normalized_prism_lower i j hji Y a δ hδ hδ1
    hq hA hB hE hH hinner houter hmean hU hY] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hnpos Z k hfin hsub hlevel x hx
  have hsmall := hn (hfin.subset hsub) x hx
  have hpos : 0 < rescaledHeight linfNorm n (Y n ω) (a + prismLinear i j δ x) :=
    (div_pos hB (by norm_num)).trans_le hsmall
  have hshift := rescaledHeight_ge_add_of_subcloud i hnpos hfin hsub hlevel hpos
  linarith

end ParetoPeeling.HigherDim
