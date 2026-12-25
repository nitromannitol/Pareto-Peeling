import ParetoPeeling.Steps.Thm81.PhysicalPrismProbability
import ParetoPeeling.Steps.Thm81.StretchedExponential
import ParetoPeeling.Steps.Thm81.RootScaleShell

/-! Almost-sure prism-shell growth at all sufficiently large indices. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- The prism determinant is positive in absolute value for nonzero scale. -/
theorem prismLinear_abs_det_pos {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (hδ : δ ≠ 0) : 0 < |LinearMap.det (prismLinear i j δ)| := by
  apply abs_pos.mpr
  exact (LinearEquiv.isUnit_det' (prismEquiv i j hji δ hδ)).ne_zero

/-- Root-scale physical cells have sample-size independent mean intensity. -/
theorem physicalPrism_rootScale_mean {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (i j : Fin d) (δ E : ℝ) :
    (n : ℝ) * (|LinearMap.det (prismLinear i j δ)| *
      (2 * (E / (n : ℝ) ^ (1 / (d : ℝ)))) ^ d) =
      |LinearMap.det (prismLinear i j δ)| * (2 * E) ^ d := by
  rw [← mul_assoc, mul_comm (n : ℝ), mul_assoc, rootScale_cell_mean hd hn E]

/-- A fixed nonzero prism scale admits root-scale cells of any prescribed
minimum mean intensity. -/
theorem exists_physicalPrism_rootScale_mean {d : ℕ} (i j : Fin d) (hji : j ≠ i)
    (δ : ℝ) (hδ : δ ≠ 0) (L : ℝ) :
    ∃ E > 0, L ≤ |LinearMap.det (prismLinear i j δ)| * (2 * E) ^ d := by
  let D := |LinearMap.det (prismLinear i j δ)|
  have hD : 0 < D := prismLinear_abs_det_pos i j hji δ hδ
  let E := max 1 (L / D + 1)
  have hE : 1 ≤ E := le_max_left _ _
  have hEL : L / D + 1 ≤ E := le_max_right _ _
  have hpow : 2 * E ≤ (2 * E) ^ d :=
    le_self_pow₀ (by linarith) (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  refine ⟨E, by linarith, ?_⟩
  have hL : L ≤ D * E := by
    have := (div_le_iff₀ hD).mp (show L / D ≤ E by linarith)
    nlinarith
  nlinarith

/-- Stretched-exponential shell tails give almost-sure growth for every
sufficiently large index, uniformly on the innermost physical shell. -/
theorem poisson_ae_eventually_physicalPrismShell_lower {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Set (Space d))
    (U : Set (Space d)) (N m : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h ε : ℕ → ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U (N n)))
    (hgeom : ∀ᶠ n in atTop, 0 < h n ∧ 0 ≤ ε n ∧ 8 * ε n < h n ∧
      (∀ ℓ < m n, ∀ t a s, physicalPrismCell i j δ (h n) (ε n) (ℓ + 1) t a s ⊆ U) ∧
      Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
        (N n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * ε n) ^ d))
    (hcount : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ (m n : ℝ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x ∈ physicalPrismShell i j δ (h n) (ε n) 0,
        (m n : ℝ) / 4 ≤ heightReal linfNorm (Y n ω) x := by
  have hp : 0 < Fintype.card (PrismVertexLabel i) :=
    Fintype.card_pos_iff.mpr ⟨(true, ⟨j, hji⟩, true)⟩
  have hp' : (0 : ℝ) < 8 * (Fintype.card (PrismVertexLabel i) : ℝ) := by positivity
  let A : ℕ → Set Ω := fun n => {ω | (Y n ω).Finite ∧
    ∃ x ∈ physicalPrismShell i j δ (h n) (ε n) 0,
      heightReal linfNorm (Y n ω) x < (m n : ℝ) / 4}
  have ht : ∀ᶠ n in atTop, P (A n) ≤ ENNReal.ofReal
      (Real.exp (-(c / (8 * (Fintype.card (PrismVertexLabel i) : ℝ))) * (n : ℝ) ^ α)) := by
    filter_upwards [hY, hgeom, hcount] with n hn ⟨hh, he, hg, hs, hm⟩ hcnt
    refine (poisson_restricted_physicalPrismShell_height_le_tail i j hji hn δ (h n) (ε n)
      hδ hδ1 hh he hg (m n) hs hm).trans ?_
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
