import ParetoPeeling.Steps.Thm81.PoissonOccupancyBound

/-! One-cell occupancy probabilities for Poisson chain lower bounds. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ParetoPeeling.HigherDim

/-- The occupancy probability of a finite-intensity Poisson cell. -/
theorem poisson_real_cell_occupied_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : Set (Space d))
    (hB : MeasurableSet B) (hfin : μ B < ∞) :
    P.real {ω | (X ω ∩ B).Nonempty} = 1 - Real.exp (-(μ B).toReal) := by
  have hlaw := (hX.hasLaw_encard_inter B hB hfin).measure_eq
    (p := fun n : ℕ∞ => n ≠ 0) (MeasurableSet.of_discrete)
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at hlaw
  have hpre : ((↑) : ℕ → ℕ∞) ⁻¹' {n | n ≠ 0} = {n : ℕ | n ≠ 0} := by
    ext n
    simp
  rw [hpre] at hlaw
  have heq : P.real {ω | (X ω ∩ B).Nonempty} =
      (poissonMeasure (μ B).toNNReal).real {n : ℕ | n ≠ 0} := by
    apply congrArg ENNReal.toReal
    simpa only [Set.encard_ne_zero] using hlaw
  have hsum := measureReal_add_measureReal_compl (μ := poissonMeasure (μ B).toNNReal)
    (show MeasurableSet ({0} : Set ℕ) from MeasurableSet.of_discrete)
  have hz : (poissonMeasure (μ B).toNNReal).real {0} = Real.exp (-(μ B).toReal) := by
    rw [poissonMeasure_real_singleton]
    simp [ENNReal.coe_toNNReal_eq_toReal]
  have hcomp : ({0} : Set ℕ)ᶜ = {n : ℕ | n ≠ 0} := by ext n; simp
  rw [hcomp, hz, probReal_univ] at hsum
  linarith

/-- A uniform positive lower bound on cell intensity gives a uniform positive
lower bound on its occupancy probability. -/
theorem poisson_real_cell_occupied_ge {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (B : Set (Space d))
    (hB : MeasurableSet B) (hfin : μ B < ∞) (a : ℝ)
    (ha : a ≤ (μ B).toReal) :
    1 - Real.exp (-a) ≤ P.real {ω | (X ω ∩ B).Nonempty} := by
  rw [poisson_real_cell_occupied_eq hX B hB hfin]
  have h := Real.exp_le_exp.mpr (neg_le_neg ha)
  linarith

end ParetoPeeling.HigherDim
