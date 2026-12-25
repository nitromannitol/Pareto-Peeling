import ParetoPeeling.Steps.Thm81.DominatedGridChain
import ParetoPeeling.Steps.Thm81.PoissonRecenter

/-! Factorial chain bounds on translated rectangles. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ParetoPeeling.HigherDim

/-- A translated closed rectangle obeys the same factorial chain bound. -/
theorem poisson_restricted_translated_rectangle_chain_le {d r n : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} {U : Set (Space d)}
    (hX : IsPoissonPointProcess P X (poissonIntensity U n))
    (a q : Space d) (hq : ∀ j, 0 ≤ q j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (a j) (a j + q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      ((n : ℝ) * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d := by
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
  exact (measureReal_mono hsub).trans
    (poisson_restricted_closed_rectangle_chain_le hd (poisson_recenter_restricted hX a) q hq)

end ParetoPeeling.HigherDim
