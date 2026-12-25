import ParetoPeeling.Steps.Thm81.NormalizedPrismRootScaleGrowth
import ParetoPeeling.Steps.Thm81.PrismQuantitativeMean

/-! Quantitative lower growth in a normalized thin prism. -/

open Set Filter MeasureTheory ProbabilityTheory

namespace ParetoPeeling.HigherDim

/-- A prism of normalized radius `R` and thin scale `δ` has rescaled
height at least a constant times `R * δ^(1/d)` on a central box. -/
theorem poisson_ae_eventually_quantitative_prism_lower {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Set (Space d))
    {U : Set (Space d)} (a : Space d) {δ R E₀ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 < R) (hE₀ : 0 < E₀)
    (hmean : Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
      |LinearMap.det (prismLinear i j 1)| * (2 * E₀) ^ d)
    (hU : ∀ z : Space d, (∀ k, |z k| < R) → a + prismLinear i j δ z ∈ U)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x : Space d, (∀ k, |x k| ≤ R / 256) →
        R * δ ^ (1 / (d : ℝ)) / (1152 * E₀) ≤
          rescaledHeight linfNorm n (Y n ω) (a + prismLinear i j δ x) := by
  let t := δ ^ (1 / (d : ℝ))
  let E := E₀ / t
  let H := 9 * E
  let A := R / (16 * H)
  have ht : 0 < t := Real.rpow_pos_of_pos hδ _
  have hE : 0 < E := div_pos hE₀ ht
  have hH : 0 < H := by dsimp [H]; positivity
  have hA : 0 < A := div_pos hR (by positivity)
  have hAH : A * H = R / 16 := by dsimp [A]; field_simp
  have houter : 2 * (A + A) * H < R := by nlinarith
  have hinner : 8 * (R / 256) < A * H := by linarith
  have hmean' : Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
      |LinearMap.det (prismLinear i j δ)| * (2 * E) ^ d := by
    dsimp only [E, t]
    rw [prism_scaled_cell_mean i j hji hδ E₀]
    exact hmean
  have h := poisson_ae_eventually_rootScale_normalized_prism_lower i j hji Y a δ hδ hδ1
    (show 0 < R / 256 by positivity) hA.le hA hE.le (show 8 * E < H by dsimp [H]; linarith)
    hinner houter hmean' hU hY
  have heq : A / 8 = R * t / (1152 * E₀) := by
    dsimp [A, H, E]
    field_simp
    ring
  simpa [heq, t] using h

end ParetoPeeling.HigherDim
