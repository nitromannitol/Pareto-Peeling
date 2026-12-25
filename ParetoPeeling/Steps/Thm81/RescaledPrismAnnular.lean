import ParetoPeeling.Steps.Thm81.TranslatedPrismAnnular

/-! Rescaled annular prism growth. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- A root-scale number of occupied prism shells gives a positive lower
bound for rescaled height on the translated annular box. -/
theorem poisson_ae_eventually_rescaled_prism_annular_lower {d : ℕ}
    (i j : Fin d) (hji : j ≠ i) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Set (Space d))
    (U : Set (Space d)) (r m : ℕ → ℕ) (a : Space d)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (q : ℝ) (hq : 0 ≤ q) (h ε : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hY : ∀ᶠ n in atTop, IsPoissonPointProcess P (Y n) (poissonIntensity U n))
    (hgeom : ∀ᶠ n in atTop, 0 < h n ∧ 0 ≤ ε n ∧ 8 * ε n < h n ∧ ε n ≤ q ∧
      8 * q < ((r n : ℝ) + 1) * h n ∧
      (∀ ℓ < m n, ∀ t b s z, z ∈ physicalPrismCell i j δ (h n) (ε n) (r n + ℓ) t b s →
        a + z ∈ U) ∧
      Real.log (2 * (Fintype.card (PrismVertexLabel i) : ℝ)) ≤
        (n : ℝ) * (|LinearMap.det (prismLinear i j δ)| * (2 * ε n) ^ d))
    (hcount : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / (d : ℝ)) ≤ (m n : ℝ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (Y n ω).Finite →
      ∀ x : Space d, (∀ k, |x k| ≤ q) →
        c / 4 ≤ rescaledHeight linfNorm n (Y n ω) (a + prismLinear i j δ x) := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have ha : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd
  filter_upwards [poisson_ae_eventually_translated_physicalPrism_annular_lower i j hji
    Y U id r m a δ hδ hδ1 q hq h ε hc ha hY hgeom hcount] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1, hcount] with n hn hnpos hcnt
  intro hf x hx
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hnpos)
  have hp : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hnr _
  have hh := hn hf x hx
  rw [rescaledHeight, Real.rpow_neg hnr.le]
  have hb : c / 4 ≤ ((n : ℝ) ^ (1 / (d : ℝ)))⁻¹ * ((m n : ℝ) / 4) := by
    apply (le_div_iff₀ hp).2 at hcnt
    calc
      c / 4 ≤ ((m n : ℝ) / ((n : ℝ) ^ (1 / (d : ℝ)))) / 4 :=
        div_le_div_of_nonneg_right hcnt (by norm_num)
      _ = _ := by ring
  exact hb.trans (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le))

end ParetoPeeling.HigherDim
