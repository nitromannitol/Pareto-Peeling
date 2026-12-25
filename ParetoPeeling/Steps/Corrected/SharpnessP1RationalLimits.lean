import ParetoPeeling.Steps.Corrected.SharpnessP1OpenRectangle

/-! # Simultaneous rectangle-chain limits at rational points -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ParetoPeeling

universe u

/-- Both local rectangle-chain profiles converge at all rational query points
in the coordinate square, on a single event of probability one. -/
theorem sharpnessP1_ae_rational_rectangle_limits (hI : LongestChainBoxInput)
    (R D : ℝ) (hR : 2 < R) (hD : 8 * (R + 1) < D)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity (sharpnessOrderHull (sharpnessSource R D)) fun _ => (n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ q r : ℚ, |(q : ℝ)| < 1 / 3 → |(r : ℝ)| < 1 / 3 →
      Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < (q : ℝ) ∧
          -1 < z 1 ∧ z 1 < (r : ℝ)})).toNat : ℝ))
        atTop (𝓝 (2 * Real.sqrt ((R + (q : ℝ)) * (1 + (r : ℝ))))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (X n ω ∩ {z : Plane | (q : ℝ) < z 0 ∧ z 0 < 1 ∧
          (r : ℝ) < z 1 ∧ z 1 < R})).toNat : ℝ))
        atTop (𝓝 (2 * Real.sqrt ((1 - (q : ℝ)) * (R - (r : ℝ))))) := by
  let U := sharpnessOrderHull (sharpnessSource R D)
  have hU : MeasurableSet U := (sharpnessOrderHull_isOpen _).measurableSet
  have hUb : Bornology.IsBounded U := sharpnessOrderHull_isBounded _ (sharpnessSource_isBounded hR hD)
  refine ae_all_iff.2 fun q => ae_all_iff.2 fun r => ?_
  by_cases hq : |(q : ℝ)| < 1 / 3
  · by_cases hr : |(r : ℝ)| < 1 / 3
    · have hq' := abs_lt.mp hq
      have hr' := abs_lt.mp hr
      have hswsub : {z : Plane | -R < z 0 ∧ z 0 < (q : ℝ) ∧ -1 < z 1 ∧ z 1 < (r : ℝ)} ⊆ U := by
        intro z hz
        apply sharpnessCore_in_orderHull
        exact ⟨hz.1, by linarith [hz.2.1], hz.2.2.1, by linarith [hz.2.2.2]⟩
      have hnesub : {z : Plane | (q : ℝ) < z 0 ∧ z 0 < 1 ∧ (r : ℝ) < z 1 ∧ z 1 < R} ⊆ U := by
        intro z hz
        apply sharpnessCore_in_orderHull
        exact ⟨by linarith [hz.1], hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩
      have hsw := sharpnessP1_open_rectangle_chain_limit hI U hU hUb (pt (-R) (-1))
        (pt q r) (by simp only [pt_zero]; linarith) (by simp only [pt_one]; linarith)
        (by simpa only [pt_zero, pt_one] using hswsub) Ω P X hX
      have hne := sharpnessP1_open_rectangle_chain_limit hI U hU hUb (pt q r)
        (pt 1 R) (by simp only [pt_zero]; linarith) (by simp only [pt_one]; linarith)
        (by simpa only [pt_zero, pt_one] using hnesub) Ω P X hX
      filter_upwards [hsw, hne] with ω hsw hne
      intro _ _
      constructor
      · simpa only [pt_zero, pt_one, sub_neg_eq_add, sub_neg_eq_add, add_comm] using hsw
      · simpa only [pt_zero, pt_one] using hne
    · exact Filter.Eventually.of_forall (fun _ _ hr' => (hr hr').elim)
  · exact Filter.Eventually.of_forall (fun _ hq' => (hq hq').elim)

end ParetoPeeling
