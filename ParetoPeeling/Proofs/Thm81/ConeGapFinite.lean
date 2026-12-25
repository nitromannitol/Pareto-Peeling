import ParetoPeeling.Steps.Thm81.Chains

/-! # Theorem 8.1: the Poisson clouds of the cone-gap test are finite and lie in `U`

Part (e) of the sub-steps of `Thm81ConeGapAE` (the cone-gap lemma): almost
surely, every cloud `X n` of intensity `n U` is finite and contained in `U`. The count of a set of
finite mean measure is almost surely finite (`poisson_ae_finite_inter`), and a set of zero mean
measure is almost surely avoided (`poisson_ae_avoids_null`); the complement of the open set `U`
has zero intensity, and the total intensity is finite because `U` is bounded. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Almost surely, for all `n ≥ 1`, the Poisson cloud `X n` of intensity `n U` is finite and
contained in `U`, for a bounded open set `U`. -/
theorem coneGap_ae_finite_inside {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → (X n ω).Finite ∧ X n ω ⊆ U := by
  have hUc : MeasurableSet Uᶜ := hU.isClosed_compl.measurableSet
  have key : ∀ n : ℕ, ∀ᵐ ω ∂P, 1 ≤ n → (X n ω).Finite ∧ X n ω ⊆ U := by
    intro n
    by_cases hn : 1 ≤ n
    · have htop : poissonIntensity U n univ < ⊤ := by
        unfold poissonIntensity
        rw [withDensity_const, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUb.measure_lt_top
      have hnull : poissonIntensity U n Uᶜ = 0 := by
        unfold poissonIntensity
        rw [withDensity_const, Measure.smul_apply, Measure.restrict_apply hUc,
          Set.compl_inter_self, measure_empty, smul_zero]
      filter_upwards [poisson_ae_finite_inter (hX n hn) MeasurableSet.univ htop,
        poisson_ae_avoids_null (hX n hn) hUc hnull] with ω hfin hout
      intro _
      refine ⟨by simpa using hfin, ?_⟩
      intro x hx
      by_contra hxU
      exact (Set.eq_empty_iff_forall_notMem.mp hout) x ⟨hx, hxU⟩
    · exact Filter.Eventually.of_forall fun ω h => absurd h hn
  filter_upwards [ae_all_iff.2 key] with ω hω
  exact hω

end ParetoPeeling.HigherDim
