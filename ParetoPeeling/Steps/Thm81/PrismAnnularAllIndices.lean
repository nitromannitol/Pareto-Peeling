import ParetoPeeling.Steps.Thm81.PhysicalPrismAllIndices
import ParetoPeeling.Steps.Thm81.PrismAnnularProbability

/-! Almost-sure prism-shell growth at all sufficiently large indices. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Stretched-exponential shell tails give almost-sure growth for every
sufficiently large index, uniformly on the annular prism box. -/
theorem poisson_ae_eventually_physicalPrism_annular_lower {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Set (Space d))
    (U : Set (Space d)) (N r m : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (q : ℝ) (hq : 0 ≤ q) (h ε : ℕ → ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U (N n)))
    (hgeom : ∀ᶠ n in atTop, 0 < h n ∧ 0 ≤ ε n ∧ 8 * ε n < h n ∧ ε n ≤ q ∧
      8 * q < ((r n : ℝ) + 1) * h n ∧
      (∀ ℓ < m n, ∀ t a s, physicalPrismCell i j δ (h n) (ε n) (r n + ℓ) t a s ⊆ U) ∧
      Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
        (N n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * ε n) ^ d))
    (hcount : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ (m n : ℝ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x : Space d, (∀ k, |x k| ≤ q) →
        (m n : ℝ) / 4 ≤ heightReal linfNorm (Y n ω) (prismLinear i j δ x) := by
  have hp : 0 < Fintype.card (PrismVertexLabel i) :=
    Fintype.card_pos_iff.mpr ⟨(true, ⟨j, hji⟩, true)⟩
  have hp' : (0 : ℝ) < 8 * (Fintype.card (PrismVertexLabel i) : ℝ) := by positivity
  let A : ℕ → Set Ω := fun n => {ω | (Y n ω).Finite ∧
    ∃ x : Space d, (∀ k, |x k| ≤ q) ∧
      heightReal linfNorm (Y n ω) (prismLinear i j δ x) < (m n : ℝ) / 4}
  have ht : ∀ᶠ n in atTop, P (A n) ≤ ENNReal.ofReal
      (Real.exp (-(c / (8 * (Fintype.card (PrismVertexLabel i) : ℝ))) * (n : ℝ) ^ α)) := by
    filter_upwards [hY, hgeom, hcount] with n hn ⟨hh, he, hg, heq, hr, hs, hm⟩ hcnt
    refine (poisson_restricted_physicalPrism_annular_height_le_tail i j hji hn δ (h n) (ε n)
      hδ hδ1 hh he hg q hq heq (r n) (m n) hr hs hm).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := div_le_div_of_nonneg_right hcnt hp'.le
    calc
      -((m n : ℝ) / (8 * (Fintype.card (PrismVertexLabel i) : ℝ))) ≤
          -(c * (n : ℝ) ^ α / (8 * (Fintype.card (PrismVertexLabel i) : ℝ))) := neg_le_neg hh
      _ = _ := by ring
  filter_upwards [ae_eventually_notMem_of_eventual_stretched_exponential_bound P A
    (div_pos hc hp') hα ht] with ω hω
  filter_upwards [hω] with n hn hf x hx
  by_contra hnot
  exact hn ⟨hf, x, hx, lt_of_not_ge hnot⟩

end ParetoPeeling.HigherDim
