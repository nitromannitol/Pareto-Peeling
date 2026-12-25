import ParetoPeeling.Steps.Thm81.IsotropicShellCellDisjoint
import ParetoPeeling.Steps.Thm81.GeneralShellOccupancy

/-! Poisson concentration for isotropic peeling shell growth. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- With high probability, sufficiently occupied isotropic shells force
peeling height at least `m / 4` on the central coordinate box. -/
theorem poisson_isotropicShell_height_le_tail {d : ℕ} (i : Fin d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hY : IsPoissonPointProcess P Y μ) {h ε : ℝ}
    (hh : 0 < h) (hε : 0 ≤ ε) (hgap : 4 * ε < h) (m : ℕ)
    (hfin : ∀ ℓ j s, μ (isotropicShellCell h ε ℓ j s) < ∞)
    (hmean : ∀ ℓ < m, ∀ j s,
      Real.log (2 * ((d * 2 : ℕ) : ℝ)) ≤ (μ (isotropicShellCell h ε ℓ j s)).toReal) :
    P {ω | (Y ω).Finite ∧ ∃ x : Space d, (∀ j, |x j| ≤ ε) ∧
        heightReal linfNorm (Y ω) x < (m : ℝ) / 4} ≤
      ENNReal.ofReal (Real.exp (-((m : ℝ) / (8 * ((d * 2 : ℕ) : ℝ))))) := by
  classical
  let e : Fin d × Bool ≃ Fin (d * 2) :=
    ((Equiv.refl (Fin d)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let C : ℕ → Fin (d * 2) → Set (Space d) := fun ℓ c =>
    isotropicShellCell h ε ℓ (e.symm c).1 (e.symm c).2
  let G : Ω → Finset ℕ := fun ω => (Finset.range m).filter fun ℓ =>
    ∀ j s, (Y ω ∩ isotropicShellCell h ε ℓ j s).Nonempty
  have hd : 0 < d * 2 := Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) (by decide)
  have hbound := Thm81.poisson_measure_few_good_levels_le_of_mean hY m (d * 2) hd C
    (fun ℓ c => measurableSet_isotropicShellCell h ε ℓ _ _)
    (fun ℓ c => hfin ℓ _ _) (fun ℓ hℓ c => hmean ℓ hℓ _ _) ?_ G ?_
  · apply (measure_mono ?_).trans hbound
    intro ω hω
    obtain ⟨hfinite, x, hx, hheight⟩ := hω
    have hocc : ∀ ℓ ∈ G ω, ∀ j s, (Y ω ∩ isotropicShellCell h ε ℓ j s).Nonempty := by
      intro ℓ hℓ
      exact (Finset.mem_filter.mp hℓ).2
    have hgrowth := card_le_heightReal_of_occupied_isotropic_shells i hfinite hh hε hgap (G ω) hocc hx
    simp only [Set.mem_setOf_eq, not_le]
    linarith
  · intro ℓ ℓ' c c' hne
    apply isotropicShellCell_disjoint hh (by linarith) ℓ ℓ' (e.symm c).1 (e.symm c').1
      (e.symm c).2 (e.symm c').2
    intro heq
    apply hne
    simp only [Prod.mk.injEq] at heq
    have hc : c = c' := e.symm.injective (Prod.ext heq.2.1 heq.2.2)
    exact Prod.ext heq.1 hc
  · intro ω ℓ hℓ hocc
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hℓ, ?_⟩
    intro j s
    simpa [C] using hocc (e (j, s))

end ParetoPeeling.HigherDim
