import ParetoPeeling.Steps.Corrected.SharpnessP1RectangleLimit

/-! # Rectangle approximation of open rectangles -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ParetoPeeling

/-- An open rectangle is exhausted and enclosed by closed rectangles whose
area coefficients converge to that of the open rectangle. -/
theorem sharpnessP1_open_rectangle_approximation
    (U : Set Plane) (a b : Plane) (ha : a 0 < b 0) (hb : a 1 < b 1)
    (hsub : {z : Plane | a 0 < z 0 ∧ z 0 < b 0 ∧ a 1 < z 1 ∧ z 1 < b 1} ⊆ U)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ p q r s : Plane,
      p 0 < q 0 ∧ p 1 < q 1 ∧ r 0 < s 0 ∧ r 1 < s 1 ∧
      {z : Plane | a 0 < z 0 ∧ z 0 < b 0 ∧ a 1 < z 1 ∧ z 1 < b 1} ⊆ rect p q ∧
      rect r s ⊆ {z : Plane | a 0 < z 0 ∧ z 0 < b 0 ∧ a 1 < z 1 ∧ z 1 < b 1} ∧
      rect r s ⊆ U ∧
      |2 * Real.sqrt ((q 0 - p 0) * (q 1 - p 1)) -
        2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1))| < δ ∧
      |2 * Real.sqrt ((s 0 - r 0) * (s 1 - r 1)) -
        2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1))| < δ := by
  let g : ℝ → ℝ := fun t => 2 * Real.sqrt (((b 0 + t) - (a 0 - t)) * ((b 1 + t) - (a 1 - t)))
  let h : ℝ → ℝ := fun t => 2 * Real.sqrt (((b 0 - t) - (a 0 + t)) * ((b 1 - t) - (a 1 + t)))
  have hg : ContinuousAt g 0 := by dsimp [g]; fun_prop
  have hh : ContinuousAt h 0 := by dsimp [h]; fun_prop
  obtain ⟨rg, hrg, hgc⟩ := Metric.continuousAt_iff.1 hg δ hδ
  obtain ⟨rh, hrh, hhc⟩ := Metric.continuousAt_iff.1 hh δ hδ
  let t : ℝ := min (min rg rh) (min (b 0 - a 0) (b 1 - a 1)) / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have htrg : t < rg := by dsimp [t]; have := min_le_left (min rg rh) (min (b 0 - a 0) (b 1 - a 1)); have := min_le_left rg rh; linarith
  have htrh : t < rh := by dsimp [t]; have := min_le_left (min rg rh) (min (b 0 - a 0) (b 1 - a 1)); have := min_le_right rg rh; linarith
  have ht0 : 2 * t < b 0 - a 0 := by dsimp [t]; have := min_le_right (min rg rh) (min (b 0 - a 0) (b 1 - a 1)); have := min_le_left (b 0 - a 0) (b 1 - a 1); linarith
  have ht1 : 2 * t < b 1 - a 1 := by dsimp [t]; have := min_le_right (min rg rh) (min (b 0 - a 0) (b 1 - a 1)); have := min_le_right (b 0 - a 0) (b 1 - a 1); linarith
  have hg' := hgc (show dist t 0 < rg by simpa [Real.dist_eq, abs_of_pos ht] using htrg)
  have hh' := hhc (show dist t 0 < rh by simpa [Real.dist_eq, abs_of_pos ht] using htrh)
  simp only [Real.dist_eq, g, h, sub_zero, add_zero] at hg' hh'
  refine ⟨pt (a 0 - t) (a 1 - t), pt (b 0 + t) (b 1 + t),
    pt (a 0 + t) (a 1 + t), pt (b 0 - t) (b 1 - t), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [pt_zero, pt_one]
  · linarith
  · linarith
  · linarith
  · linarith
  · intro z hz
    simp only [rect, pt_zero, pt_one, mem_setOf_eq] at *
    rcases hz with ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro z hz
    simp only [rect, pt_zero, pt_one, mem_setOf_eq] at *
    rcases hz with ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro z hz
    apply hsub
    simp only [rect, pt_zero, pt_one, mem_setOf_eq] at *
    rcases hz with ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact hg'
  · exact hh'

universe u

/-- The scaled longest chain in a fixed open rectangle converges almost
surely to twice the square root of its area. -/
theorem sharpnessP1_open_rectangle_chain_limit (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (a b : Plane) (ha : a 0 < b 0) (hb : a 1 < b 1)
    (hsub : {z : Plane | a 0 < z 0 ∧ z 0 < b 0 ∧ a 1 < z 1 ∧ z 1 < b 1} ⊆ U)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((longestChain (X n ω ∩
        {z : Plane | a 0 < z 0 ∧ z 0 < b 0 ∧ a 1 < z 1 ∧ z 1 < b 1})).toNat : ℝ))
      atTop (𝓝 (2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)))) := by
  apply sharpnessP1_chain_limit_of_rectangle_approximation hI U _ hU hUb ?_ _ ?_ Ω P X hX
  · measurability
  · intro δ hδ
    exact sharpnessP1_open_rectangle_approximation U a b ha hb hsub δ hδ

end ParetoPeeling
