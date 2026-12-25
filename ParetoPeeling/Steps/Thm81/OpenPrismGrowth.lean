import ParetoPeeling.Steps.Thm81.PrismGrowthRestricted
import ParetoPeeling.Steps.Thm81.OpenPrism

/-! Simultaneous baseline growth on countable families of open prisms. -/

open Set Filter MeasureTheory ProbabilityTheory

namespace ParetoPeeling.HigherDim

/-- A single almost-sure event controls a countable family of open prisms
contained in the intensity domain. -/
theorem poisson_ae_countable_open_prism_baseline {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    {ι : Type*} [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d)) {U : Set (Space d)}
    (a : ι → Space d) (δ R : ι → ℝ)
    (hδ : ∀ t, 0 < δ t) (hδ1 : ∀ t, δ t ≤ 1) (hR : ∀ t, 0 < R t)
    (hU : ∀ t, openPrism i j (a t) (δ t) (R t) ⊆ U)
    (hX : ∀ᶠ n in atTop, IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ t, ∀ᶠ n in atTop, ∀ k : ℕ,
      (X n ω).Finite →
      (∀ z ∈ X n ω ∩ openPrism i j (a t) (δ t) (R t),
        (k : ℝ) ≤ heightReal linfNorm (X n ω) z) →
      ∀ x : Space d, (∀ l, |x l| ≤ R t / 256) →
        ((n : ℝ) ^ (-(1 / (d : ℝ)))) * (k : ℝ) +
          c * R t * (δ t) ^ (1 / (d : ℝ)) ≤
          rescaledHeight linfNorm n (X n ω) (a t + prismLinear i j (δ t) x) := by
  apply poisson_ae_countable_restricted_prism_baseline i j hji X
    (fun t => openPrism i j (a t) (δ t) (R t)) a δ R hδ hδ1 hR
  · intro t
    exact (isOpen_openPrism i j hji (a t) (δ t) (R t) (ne_of_gt (hδ t))).measurableSet
  · exact hU
  · intro t z hz
    exact mem_openPrism i j (a t) (δ t) (R t) hz
  · exact hX

end ParetoPeeling.HigherDim
