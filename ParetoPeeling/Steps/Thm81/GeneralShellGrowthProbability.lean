import ParetoPeeling.Steps.Thm81.OrderedShellGrowth
import ParetoPeeling.Steps.Thm81.GeneralShellOccupancy

/-! Poisson growth from arbitrary ordered witness shells. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Disjoint occupied cells with ordered strict-witness geometry force a
uniform peeling-height lower bound, with an exponential failure bound. -/
theorem poisson_ordered_shell_height_le_tail {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hY : IsPoissonPointProcess P Y μ) (m p : ℕ) (hp : 0 < p)
    (C : ℕ → Fin p → Set (Space d)) (shell : ℕ → Set (Space d))
    (Q : Set (Space d))
    (hCm : ∀ ℓ c, MeasurableSet (C ℓ c))
    (hCfin : ∀ ℓ c, μ (C ℓ c) < ∞)
    (hCmean : ∀ ℓ < m, ∀ c, Real.log (2 * (p : ℝ)) ≤ (μ (C ℓ c)).toReal)
    (hCdisj : ∀ ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C ℓ c) (C ℓ' c'))
    (hpair : ∀ (ω : Ω) ℓ j, ℓ < j → (∀ c, (Y ω ∩ C j c).Nonempty) →
      ∀ x ∈ shell ℓ, Thm81.HasStrictSignedConeWitnesses (Y ω ∩ shell j) x)
    (hquery : ∀ (ω : Ω) j, (∀ c, (Y ω ∩ C j c).Nonempty) →
      ∀ x ∈ Q, Thm81.HasStrictSignedConeWitnesses (Y ω ∩ shell j) x) :
    P {ω | (Y ω).Finite ∧ ∃ x ∈ Q,
        heightReal linfNorm (Y ω) x < (m : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * (p : ℝ))))) := by
  classical
  let G : Ω → Finset ℕ := fun ω => (Finset.range m).filter fun ℓ =>
    ∀ c, (Y ω ∩ C ℓ c).Nonempty
  have htail := Thm81.poisson_measure_few_good_levels_le_of_mean hY m p hp C
    hCm hCfin hCmean hCdisj G (by
      intro ω ℓ hℓ hocc
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ, hocc⟩)
  apply (measure_mono ?_).trans htail
  intro ω hω
  obtain ⟨hfinite, x, hx, hheight⟩ := hω
  have hocc : ∀ ℓ ∈ G ω, ∀ c, (Y ω ∩ C ℓ c).Nonempty := by
    intro ℓ hℓ
    exact (Finset.mem_filter.mp hℓ).2
  have hgrowth := card_le_heightReal_of_ordered_shells i hfinite (G ω) shell Q
    (by intro ℓ j hℓ hj hlt z hz; exact hpair ω ℓ j hlt (hocc j hj) z hz)
    (by intro j hj z hz; exact hquery ω j (hocc j hj) z hz) x hx
  simp only [Set.mem_setOf_eq, not_le]
  linarith

/-- Ordered-shell growth adds to any integer baseline in a finite larger cloud. -/
theorem poisson_ordered_shell_baseline_le_tail {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hY : IsPoissonPointProcess P Y μ) (m p : ℕ) (hm : 0 < m) (hp : 0 < p)
    (C : ℕ → Fin p → Set (Space d)) (shell : ℕ → Set (Space d))
    (Q : Set (Space d))
    (hCm : ∀ ℓ c, MeasurableSet (C ℓ c))
    (hCfin : ∀ ℓ c, μ (C ℓ c) < ∞)
    (hCmean : ∀ ℓ < m, ∀ c, Real.log (2 * (p : ℝ)) ≤ (μ (C ℓ c)).toReal)
    (hCdisj : ∀ ℓ ℓ' c c', (ℓ, c) ≠ (ℓ', c') → Disjoint (C ℓ c) (C ℓ' c'))
    (hpair : ∀ (ω : Ω) ℓ j, ℓ < j → (∀ c, (Y ω ∩ C j c).Nonempty) →
      ∀ x ∈ shell ℓ, Thm81.HasStrictSignedConeWitnesses (Y ω ∩ shell j) x)
    (hquery : ∀ (ω : Ω) j, (∀ c, (Y ω ∩ C j c).Nonempty) →
      ∀ x ∈ Q, Thm81.HasStrictSignedConeWitnesses (Y ω ∩ shell j) x)
    (A : Ω → Set (Space d)) (k : ℕ) :
    P {ω | (A ω).Finite ∧ Y ω ⊆ A ω ∧
        (∀ z ∈ Y ω, (k : ℝ) ≤ heightReal linfNorm (A ω) z) ∧
        ∃ x ∈ Q, heightReal linfNorm (A ω) x < (k : ℝ) + (m : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * (p : ℝ))))) := by
  apply (measure_mono ?_).trans
    (poisson_ordered_shell_height_le_tail i hY m p hp C shell Q hCm hCfin hCmean hCdisj hpair hquery)
  intro ω hω
  obtain ⟨hfin, hsub, hbase, x, hx, hheight⟩ := hω
  refine ⟨hfin.subset hsub, x, hx, ?_⟩
  by_contra hn
  have hlower : (m : ℝ) / 4 ≤ heightReal linfNorm (Y ω) x := le_of_not_gt hn
  have hmpos : (0 : ℝ) < (m : ℝ) / 4 := by positivity
  have hshift := heightReal_ge_add_of_subcloud i hfin hsub hbase (lt_of_lt_of_le hmpos hlower)
  linarith

end ParetoPeeling.HigherDim
