import ParetoPeeling.Steps.Thm81.PrismAnnularAllIndices
import ParetoPeeling.Steps.Thm81.PoissonRecenter
import ParetoPeeling.Steps.Thm81.PeelTranslation

/-! Almost-sure annular prism growth at an arbitrary center. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The annular prism estimate is stable under translation of its center. -/
theorem poisson_ae_eventually_translated_physicalPrism_annular_lower {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Set (Space d))
    (U : Set (Space d)) (N r m : ℕ → ℕ) (a : Space d)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (q : ℝ) (hq : 0 ≤ q) (h ε : ℕ → ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U (N n)))
    (hgeom : ∀ᶠ n in atTop, 0 < h n ∧ 0 ≤ ε n ∧ 8 * ε n < h n ∧ ε n ≤ q ∧
      8 * q < ((r n : ℝ) + 1) * h n ∧
      (∀ ℓ < m n, ∀ t b s z, z ∈ physicalPrismCell i j δ (h n) (ε n) (r n + ℓ) t b s →
        a + z ∈ U) ∧
      Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
        (N n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * ε n) ^ d))
    (hcount : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ (m n : ℝ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x : Space d, (∀ k, |x k| ≤ q) →
        (m n : ℝ) / 4 ≤ heightReal linfNorm (Y n ω) (a + prismLinear i j δ x) := by
  have hY' : ∀ᶠ n in atTop, IsPoissonPointProcess P
      (fun ω => (fun z : Space d => z - a) '' Y n ω)
      (poissonIntensity ((fun z : Space d => a + z) ⁻¹' U) (N n)) := by
    filter_upwards [hY] with n hn
    exact poisson_recenter_restricted hn a
  have hgeom' : ∀ᶠ n in atTop, 0 < h n ∧ 0 ≤ ε n ∧ 8 * ε n < h n ∧ ε n ≤ q ∧
      8 * q < ((r n : ℝ) + 1) * h n ∧
      (∀ ℓ < m n, ∀ t b s, physicalPrismCell i j δ (h n) (ε n) (r n + ℓ) t b s ⊆
        (fun z : Space d => a + z) ⁻¹' U) ∧
      Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
        (N n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * ε n) ^ d) := by
    filter_upwards [hgeom] with n ⟨hh, he, hg, heq, hr, hs, hm⟩
    exact ⟨hh, he, hg, heq, hr, fun ℓ hℓ t b s z hz => hs ℓ hℓ t b s z hz, hm⟩
  have hp := poisson_ae_eventually_physicalPrism_annular_lower i j hji
    (fun n ω => (fun z : Space d => z - a) '' Y n ω)
    ((fun z : Space d => a + z) ⁻¹' U) N r m δ hδ hδ1 q hq h ε hc hα hY' hgeom' hcount
  filter_upwards [hp] with ω hω
  filter_upwards [hω] with n hn hf x hx
  have hx' := hn (hf.image _) x hx
  have heq : a + prismLinear i j δ x - a = prismLinear i j δ x := by abel
  rw [← heq, heightReal_linf_translate] at hx'
  exact hx'

end ParetoPeeling.HigherDim
