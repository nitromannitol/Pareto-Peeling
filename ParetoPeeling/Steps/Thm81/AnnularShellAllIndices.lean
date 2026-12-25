import ParetoPeeling.Steps.Thm81.TranslatedAnnularShellProbability
import ParetoPeeling.Steps.Thm81.StretchedExponential
import ParetoPeeling.Steps.Thm81.ShellContainment

/-! Annular shell growth for every sufficiently large sample size. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- If the number of shells grows at least like a positive power of the
index, the annular shell bound holds eventually at every index almost surely. -/
theorem poisson_ae_eventually_annular_height_lower_of_power {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Set (Space d)) (U : Set (Space d)) (N r m : ℕ → ℕ)
    (a : Space d) (q : ℝ) (h ε : ℕ → ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U (N n)))
    (hgeom : ∀ᶠ n in atTop, 0 < h n ∧ 0 ≤ ε n ∧ 4 * ε n < h n ∧ ε n ≤ q ∧
      4 * q < ((r n : ℝ) + 1) * h n ∧
      (∀ ℓ < m n, ∀ j s z, z ∈ isotropicShellCell (h n) (ε n) (r n + ℓ) j s → a + z ∈ U) ∧
      Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (N n : ℝ) * (2 * ε n) ^ d)
    (hcount : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ (m n : ℝ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x : Space d, (∀ j, |(x - a) j| ≤ q) →
        (m n : ℝ) / 4 ≤ heightReal linfNorm (Y n ω) x := by
  have hd : (0 : ℝ) < 8 * ((d * 2 : ℕ) : ℝ) := by
    have : 0 < d := Nat.zero_lt_of_lt i.isLt
    positivity
  let A : ℕ → Set Ω := fun n => {ω | (Y n ω).Finite ∧ ∃ x : Space d,
    (∀ j, |(x - a) j| ≤ q) ∧ heightReal linfNorm (Y n ω) x < (m n : ℝ) / 4}
  have htail : ∀ᶠ n in atTop, P (A n) ≤
      ENNReal.ofReal (Real.exp (-(c / (8 * ((d * 2 : ℕ) : ℝ))) * (n : ℝ) ^ α)) := by
    filter_upwards [hY, hgeom, hcount] with n hn hgn hcn
    obtain ⟨hh, he, hg, heq, hb, hs, hm⟩ := hgn
    refine (poisson_restricted_translated_annular_height_le_tail i hn a hh he hg heq
      (r n) (m n) hb hs hm).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hdiv := div_le_div_of_nonneg_right hcn hd.le
    calc
      -((m n : ℝ) / (8 * ((d * 2 : ℕ) : ℝ))) ≤
          -(c * (n : ℝ) ^ α / (8 * ((d * 2 : ℕ) : ℝ))) := neg_le_neg hdiv
      _ = -(c / (8 * ((d * 2 : ℕ) : ℝ))) * (n : ℝ) ^ α := by ring
  filter_upwards [ae_eventually_notMem_of_eventual_stretched_exponential_bound P A
    (div_pos hc hd) hα htail] with ω hω
  filter_upwards [hω] with n hn hf x hx
  by_contra hnot
  exact hn ⟨hf, x, hx, lt_of_not_ge hnot⟩

end ParetoPeeling.HigherDim
