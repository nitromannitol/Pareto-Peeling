import ParetoPeeling.Steps.Thm81.RectangleNormalization

/-! Factorial Poisson chain tails on closed rectangles. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace ParetoPeeling.HigherDim

/-- Coordinatewise chains in a closed nonnegative rectangle obey the same
factorial bound as chains in its interior, including for zero side lengths. -/
theorem poisson_homogeneous_closed_rectangle_chain_le {d r : ℕ} (hd : 0 < d) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Set (Space d)} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hX : IsPoissonPointProcess P X (ENNReal.ofReal ρ • volume))
    (q : Fin d → ℝ) (hq : ∀ j, 0 ≤ q j) :
    P.real {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (0 : ℝ) (q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ≤
      (ρ * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d := by
  let qn : ℕ → Fin d → ℝ := fun n j => q j + 1 / ((n : ℝ) + 1)
  have hp : ∀ n j, 0 < qn n j := by
    intro n j
    exact add_pos_of_nonneg_of_pos (hq j) (div_pos zero_lt_one (by positivity))
  have ht : ∀ j, Tendsto (fun n => qn n j) atTop (𝓝 (q j)) := by
    intro j
    simpa [qn] using (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)))
  have hprod : Tendsto (fun n => ∏ j, qn n j) atTop (𝓝 (∏ j, q j)) :=
    tendsto_finsetProd _ (fun j _ => ht j)
  have hlim : Tendsto (fun n => (ρ * ∏ j, qn n j) ^ r / (r.factorial : ℝ) ^ d)
      atTop (𝓝 ((ρ * ∏ j, q j) ^ r / (r.factorial : ℝ) ^ d)) :=
    ((tendsto_const_nhds.mul hprod).pow r).div_const _
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [] with n
  have hsub : {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ {z | ∀ j, z j ∈ Icc (0 : ℝ) (q j)}) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} ⊆
      {ω | ∃ x : Fin r → Space d, Function.Injective x ∧
      (∀ i, x i ∈ X ω ∩ orthantRectangle (qn n)) ∧
      (∀ i j, i ≤ j → ∀ k, x i k ≤ x j k)} := by
    intro ω ⟨x, hi, hm, ho⟩
    refine ⟨x, hi, ?_, ho⟩
    intro i
    refine ⟨(hm i).1, ?_⟩
    intro j
    exact ⟨(hm i).2 j |>.1, lt_of_le_of_lt ((hm i).2 j |>.2)
      (lt_add_of_pos_right _ (div_pos zero_lt_one (by positivity)))⟩
  exact (measureReal_mono hsub).trans
    (poisson_homogeneous_rectangle_chain_le hd ρ hρ hX (qn n) (hp n))

end ParetoPeeling.HigherDim
