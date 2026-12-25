import ParetoPeeling.Steps.Thm81.Chains
import ParetoPeeling.Steps.Thm81.LowerPeelingLimits
import ParetoPeeling.Steps.Thm81.EfficientBoundary

/-! Almost-sure finiteness and support of bounded-domain Poisson clouds. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace ParetoPeeling.HigherDim

/-- Constant Poisson intensity on a bounded set has finite total mass. -/
theorem poissonIntensity_univ_lt_top {d : ℕ} {U : Set (Space d)}
    (hU : Bornology.IsBounded U) (n : ℕ) : poissonIntensity U n univ < ⊤ := by
  rw [poissonIntensity, MeasureTheory.withDensity_const, Measure.smul_apply,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.measure_lt_top

/-- The intensity on a measurable complement of the domain is zero. -/
theorem poissonIntensity_compl_eq_zero {d : ℕ} {U : Set (Space d)}
    (hU : MeasurableSet U) (n : ℕ) : poissonIntensity U n Uᶜ = 0 := by
  rw [poissonIntensity, MeasureTheory.withDensity_const, Measure.smul_apply,
    Measure.restrict_apply hU.compl, Set.compl_inter_self]
  simp

/-- For every positive index simultaneously, bounded-domain Poisson clouds
are finite and contained in the domain. -/
theorem poisson_ae_all_finite_subset {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) (hbound : Bornology.IsBounded U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → (X n ω).Finite ∧ X n ω ⊆ U := by
  rw [ae_all_iff]
  intro n
  by_cases hn : 1 ≤ n
  · have hf := poisson_ae_finite_inter (hX n hn) MeasurableSet.univ
      (poissonIntensity_univ_lt_top hbound n)
    have hs := poisson_ae_avoids_null (hX n hn) hU.measurableSet.compl
      (poissonIntensity_compl_eq_zero hU.measurableSet n)
    filter_upwards [hf, hs] with ω hfin hsup _
    refine ⟨by simpa using hfin, ?_⟩
    intro x hx
    by_contra hnot
    have : x ∈ X n ω ∩ Uᶜ := ⟨hx, hnot⟩
    rw [hsup] at this
    exact this
  · exact Filter.Eventually.of_forall fun _ h => (hn h).elim

/-- On the Poisson probability-one event, any finite lower half-relaxed
limit has the finite-witness property. -/
theorem poisson_ae_lowerPeelingLimit_hasFiniteWitnessProperty {d : ℕ} (i : Fin d)
    {U : Set (Space d)} (hU : IsOpen U) (hbound : Bornology.IsBounded U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n : ℕ, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n))
    (v : Ω → Space d → ℝ) :
    ∀ᵐ ω ∂P, (∀ x, (v ω x : EReal) = lowerHalfRelaxedLimit
      (fun n => rescaledHeight linfNorm n (X n ω)) x) →
      HasFiniteWitnessProperty (v ω) := by
  filter_upwards [poisson_ae_all_finite_subset hU hbound X hX] with ω hω hv
  apply lowerPeelingLimit_hasFiniteWitnessProperty i (fun n => X n ω) (v ω) ?_ hv
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hω n hn).1

end ParetoPeeling.HigherDim
