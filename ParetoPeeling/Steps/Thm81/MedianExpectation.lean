import ParetoPeeling.Steps.Thm81.NaturalMedian
import ParetoPeeling.Steps.Thm81.PoissonChainIntegrability
import ParetoPeeling.Steps.Thm81.ExpectedLinearBound

/-! Controlling a median by the expectation of a nonnegative observable. -/

open Set MeasureTheory ProbabilityTheory

namespace ParetoPeeling.HigherDim

/-- The upper median inequality and Markov's inequality bound a natural-valued
median by twice the expectation. -/
theorem nat_median_le_two_mul_integral {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → ℕ) (m : ℕ)
    (hZ : Integrable (fun ω => (Z ω : ℝ)) P)
    (hm : 1 / 2 ≤ P.real {ω | m ≤ Z ω}) :
    (m : ℝ) ≤ 2 * ∫ ω, (Z ω : ℝ) ∂P := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (Z ω)) hZ (m : ℝ)
  have heq : {ω | (m : ℝ) ≤ (Z ω : ℝ)} = {ω | m ≤ Z ω} := by
    ext ω
    simp only [mem_setOf_eq, Nat.cast_le]
  rw [heq] at h
  have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Every integrable natural-valued observable has a median controlled by its
expectation. -/
theorem exists_nat_median_le_two_mul_integral {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℕ)
    (hZ : Integrable (fun ω => (Z ω : ℝ)) P) :
    ∃ m : ℕ, 1 / 2 ≤ P.real {ω | Z ω ≤ m} ∧
      1 / 2 ≤ P.real {ω | m ≤ Z ω} ∧
      (m : ℝ) ≤ 2 * ∫ ω, (Z ω : ℝ) ∂P := by
  obtain ⟨m, hlo, hhi⟩ := exists_nat_median P Z
  exact ⟨m, hlo, hhi, nat_median_le_two_mul_integral Z m hZ hhi⟩

/-- Medians of signed-cone chains in scaled intervals grow at most linearly. -/
theorem poisson_volume_linf_chain_median_linear_bound {d : ℕ}
    (k : Fin d) (s : Bool) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Set (Space d)}
    (hX : IsPoissonPointProcess P X volume) (q : Space d) (hq : q ∈ linfCone k s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∃ m : ℕ,
      1 / 2 ≤ P.real {ω | (coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat ≤ m} ∧
      1 / 2 ≤ P.real {ω | m ≤ (coneLongestChain (linfCone k s)
        (X ω ∩ coneInterval (linfCone k s) (t • q))).toNat} ∧
      (m : ℝ) ≤ 2 * (C * t + 3) := by
  obtain ⟨C, hC, hbound⟩ := poisson_volume_linf_expected_chain_linear_bound k s hX q hq
  refine ⟨C, hC, ?_⟩
  intro t ht
  let B := coneInterval (linfCone k s) (t • q)
  let Z : Ω → ℕ := fun ω => (coneLongestChain (linfCone k s) (X ω ∩ B)).toNat
  have hZ : Integrable (fun ω => (Z ω : ℝ)) P :=
    poisson_volume_linf_chain_integrable hX B
      (isClosed_coneInterval_linf k s (t • q)).measurableSet
      (isBounded_coneInterval_linf k s (t • q)) k s
  obtain ⟨m, hlo, hhi, hm⟩ := exists_nat_median_le_two_mul_integral P Z hZ
  refine ⟨m, hlo, hhi, ?_⟩
  have h := hbound t ht
  change (∫ ω, (Z ω : ℝ) ∂P) ≤ C * t + 3 at h
  linarith

end ParetoPeeling.HigherDim
