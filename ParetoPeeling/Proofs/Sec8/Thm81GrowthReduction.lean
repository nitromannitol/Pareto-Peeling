import ParetoPeeling.Proofs.Sec8.Thm81Occupancy
import ParetoPeeling.Proofs.Sec8.Thm81Frequently

/-! Reduction of almost-sure growth to deterministic occupied-cell geometry. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ParetoPeeling.Thm81

/-- An exponential tail at a number of levels tending to infinity tends to zero. -/
theorem tendsto_shell_tail_zero {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => ENNReal.ofReal (Real.exp (-((m n : ℝ) / 64)))) atTop (𝓝 0) := by
  have hm' : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hneg : Tendsto (fun n => -((m n : ℝ) / 64)) atTop atBot := by
    have hp := hm'.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 64)
    simpa only [Function.comp_def, div_eq_mul_inv, one_div, one_mul] using tendsto_neg_atTop_atBot.comp hp
  have he := Real.tendsto_exp_atBot.comp hneg
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp he

/-- If every sufficiently numerous collection of good levels gives a desired
    conclusion, that conclusion holds infinitely often almost surely. The
    deterministic geometry is isolated in `hconclusion`. -/
theorem poisson3_ae_frequently_of_good_levels {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Set Space3)
    (μ : ℕ → Measure Space3) (hY : ∀ n, HigherDim.IsPoissonPointProcess P (Y n) (μ n))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (C : ℕ → ℕ → Fin 8 → Set Space3)
    (hCm : ∀ n ℓ c, MeasurableSet (C n ℓ c))
    (hCfin : ∀ n ℓ c, μ n (C n ℓ c) < ∞)
    (hC4 : ∀ n ℓ, ℓ < m n → ∀ c, ENNReal.ofReal 4 ≤ μ n (C n ℓ c))
    (hCdisj : ∀ n ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C n ℓ c) (C n ℓ' c'))
    (G : ℕ → Ω → Finset ℕ)
    (hG : ∀ n ω ℓ, ℓ < m n → (∀ c, (Y n ω ∩ C n ℓ c).Nonempty) → ℓ ∈ G n ω)
    (A : Ω → Prop) (hA : ∀ᵐ ω ∂P, A ω) (Q : ℕ → Ω → Prop)
    (hconclusion : ∀ n ω, A ω → (m n : ℝ) ≤ 4 * (G n ω).card → Q n ω) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, Q n ω := by
  have hfreq : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, A ω → Q n ω := by
    apply ae_frequently_of_tendsto_measure_compl_zero P (fun n ω => A ω → Q n ω)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_shell_tail_zero hm) (fun _ => bot_le) ?_
    intro n
    calc
      P {ω | ¬ (A ω → Q n ω)} ≤ P {ω | ¬ ((m n : ℝ) ≤ 4 * (G n ω).card)} := by
        apply measure_mono
        intro ω hω hmany
        exact hω (fun hAω => hconclusion n ω hAω hmany)
      _ ≤ ENNReal.ofReal (Real.exp (-((m n : ℝ) / 64))) :=
        poisson3_measure_few_good_levels_le (hY n) (m n) (C n) (hCm n) (hCfin n)
          (hC4 n) (hCdisj n) (G n) (hG n)
  filter_upwards [hA, hfreq] with ω hAω hω
  exact hω.mono fun _ hn => hn hAω

end ParetoPeeling.Thm81
