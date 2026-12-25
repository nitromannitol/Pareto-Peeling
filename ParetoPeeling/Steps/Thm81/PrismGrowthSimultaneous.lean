import ParetoPeeling.Steps.Thm81.QuantitativePrismBaseline

/-! Simultaneous quantitative growth for a countable family of prisms. -/

open Set Filter MeasureTheory ProbabilityTheory

namespace ParetoPeeling.HigherDim

/-- For a fixed pair of coordinate directions, one positive constant works
for every prism in a countable family, simultaneously almost surely. -/
theorem poisson_ae_countable_prism_baseline {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {ι : Type*} [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ι → ℕ → Ω → Set (Space d)) (U : ι → Set (Space d))
    (a : ι → Space d) (δ R : ι → ℝ)
    (hδ : ∀ t, 0 < δ t) (hδ1 : ∀ t, δ t ≤ 1) (hR : ∀ t, 0 < R t)
    (hU : ∀ t (z : Space d), (∀ k, |z k| < R t) →
      a t + prismLinear i j (δ t) z ∈ U t)
    (hY : ∀ t, ∀ᶠ n in atTop, IsPoissonPointProcess P (Y t n) (poissonIntensity (U t) n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ t, ∀ᶠ n in atTop, ∀ (Z : Set (Space d)) (k : ℕ),
      Z.Finite → Y t n ω ⊆ Z →
      (∀ z ∈ Y t n ω, (k : ℝ) ≤ heightReal linfNorm Z z) →
      ∀ x : Space d, (∀ l, |x l| ≤ R t / 256) →
        ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) +
          c * R t * (δ t) ^ (1 / (d : ℝ)) ≤
          rescaledHeight linfNorm n Z (a t + prismLinear i j (δ t) x) := by
  obtain ⟨E, hE, hmean⟩ := exists_physicalPrism_rootScale_mean i j hji 1 (by norm_num)
    (Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)))
  refine ⟨(1152 * E)⁻¹, by positivity, ?_⟩
  apply ae_all_iff.mpr
  intro t
  have h := poisson_ae_eventually_quantitative_prism_baseline i j hji (Y t) (a t)
    (hδ t) (hδ1 t) (hR t) hE hmean (hU t) (hY t)
  filter_upwards [h] with ω hω
  filter_upwards [hω] with n hn Z k hfin hsub hlevel x hx
  have hh := hn Z k hfin hsub hlevel x hx
  convert hh using 1
  ring

end ParetoPeeling.HigherDim
