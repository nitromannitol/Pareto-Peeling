import ParetoPeeling.Steps.Thm81.FactorialChainTail

/-! Translated rectangle bounds for dominated Poisson intensities. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- Recentering preserves domination by homogeneous intensity. -/
theorem poisson_recenter_dominated {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (ρ : ℝ) (hX : IsPoissonPointProcess P X μ)
    (hμ : μ ≤ ENNReal.ofReal ρ • volume) (a : Space d) :
    ∃ ν : Measure (Space d), IsPoissonPointProcess P (fun ω => (fun z => z - a) '' X ω) ν ∧
      ν ≤ ENNReal.ofReal ρ • volume := by
  let e : Space d ≃ᵐ Space d := MeasurableEquiv.addLeft (-a)
  have he : (e : Space d → Space d) = fun z => z - a := by
    funext z
    simp only [e, MeasurableEquiv.coe_addLeft]
    abel
  refine ⟨μ.map e, ?_, ?_⟩
  · simpa only [he] using poisson_map_measurableEquiv hX e
  · have hm : Measure.map e (ENNReal.ofReal ρ • (volume : Measure (Space d))) =
        ENNReal.ofReal ρ • volume := by
      rw [Measure.map_smul]
      congr 1
      apply Measure.ext
      intro B hB
      rw [Measure.map_apply e.measurable hB]
      change volume ((fun z : Space d => -a + z) ⁻¹' B) = volume B
      exact measure_preimage_add volume (-a) B
    exact (Measure.map_mono hμ e.measurable).trans_eq hm

/-- Homogeneously dominated clouds obey the factorial bound in every
translated closed rectangle. -/
theorem poisson_dominated_translated_rectangle_chain_le {d r : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {μ : Measure (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X μ) (hμ : μ ≤ ENNReal.ofReal ρ • volume)
    (a q : Space d) (hq : ∀ j, 0 ≤ q j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      (ρ * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d := by
  have hsub : {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ⊆
      {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ (fun z => z - a) '' X ω ∩ {z | ∀ j, z j ∈ Icc (0 : ℝ) (q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} := by
    intro ω ⟨x, hi, hm, ho⟩
    refine ⟨fun i => x i - a, ?_, ?_, ?_⟩
    · intro i j hij
      apply hi
      have h := congrArg (fun z : Space d => z + a) hij
      simpa only [sub_add_cancel] using h
    · intro i
      refine ⟨⟨x i, (hm i).1, rfl⟩, ?_⟩
      intro j
      have hj := (hm i).2 j
      change 0 ≤ x i j - a j ∧ x i j - a j ≤ q j
      constructor <;> linarith [hj.1, hj.2]
    · intro i j hij k
      change x i k - a k ≤ x j k - a k
      linarith [ho i j hij k]
  obtain ⟨ν, hproc, hν⟩ := poisson_recenter_dominated ρ hX hμ a
  exact (measureReal_mono hsub).trans
    (poisson_dominated_closed_rectangle_chain_le hd ρ hρ hproc hν q hq)

end ParetoPeeling.HigherDim
