import ParetoPeeling.Steps.Corrected.SharpnessP1FourChainCover
import ParetoPeeling.Steps.Corrected.SharpnessP1TransitionBounds
import ParetoPeeling.Steps.Corrected.SharpnessP1BackgroundBounds

/-! # Uniform ordered-chain upper bounds for the smooth cloud -/

open Set MeasureTheory ProbabilityTheory Filter

namespace ParetoPeeling

universe u

/-- Both ordered chains are bounded by their core portions plus a common
error from the background and two transition strips, uniformly in the query. -/
theorem sharpnessP1_smooth_ordered_chain_upper (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (ε η R D B : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hR : 2 < R) (hD : 2 < D) (hB : 0 < B)
    (hbox : U ⊆ rect (pt (-B) (-B)) (pt B B))
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ q : Plane,
      |q 0| < 1 → |q 1| < 1 →
      let t := (n : ℝ) ^ (-(1 / 2 : ℝ))
      let E := 2 * Real.sqrt (η * ((2*B) * (2*B))) +
        4 * Real.sqrt (ε * (R+1+ε)) + 3*δ
      t * ((longestChain (X n ω ∩ {z : Plane | z 0 < q 0 ∧ z 1 < q 1})).toNat : ℝ) ≤
        t * ((longestChain (X n ω ∩ (sharpnessCore R ∩
          {z : Plane | z 0 < q 0 ∧ z 1 < q 1}))).toNat : ℝ) + E ∧
      t * ((longestChain (X n ω ∩ {z : Plane | q 0 < z 0 ∧ q 1 < z 1})).toNat : ℝ) ≤
        t * ((longestChain (X n ω ∩ (sharpnessCore R ∩
          {z : Plane | q 0 < z 0 ∧ q 1 < z 1}))).toNat : ℝ) + E := by
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have h := (hX n).ae_finite_inter MeasurableSet.univ
      ((sharpnessP1_smoothDensity_admissible U hη hη1).poissonIntensity_lt_top hUb n univ)
    simpa only [inter_univ] using h
  have hback := sharpnessP1_smooth_two_background_bounds hI U hU ε η R D B
    hε hε1 hη hη1 hD hB hbox Ω P X hX δ hδ
  have hstrip := sharpnessP1_smooth_four_transition_bounds hI U hU ε η R D
    hε hη hη1 hR Ω P X hX δ hδ
  filter_upwards [hfin, hback, hstrip] with ω hfin hback hstrip
  filter_upwards [hback, hstrip] with n hb hs
  intro q hq0 hq1
  have hq0' := abs_lt.mp hq0
  have hq1' := abs_lt.mp hq1
  have ht : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsw := sharpnessP1_scaled_chain_le_of_four_cover _ _ _ _ _ _ (hfin n)
    (sharpnessP1_southwest_fixed_cover ε R hR q hq0'.2 hq1'.2) _ ht
  have hne := sharpnessP1_scaled_chain_le_of_four_cover _ _ _ _ _ _ (hfin n)
    (sharpnessP1_northeast_fixed_cover ε R hR q hq0'.1 hq1'.1) _ ht
  have hs1 := hs (pt (-R-ε) (-1-ε)) (pt (-R) 1) (by simp)
  have hs2 := hs (pt (-R-ε) (-1-ε)) (pt 1 (-1)) (by simp)
  have hs3 := hs (pt 1 (-1)) (pt (1+ε) (R+ε)) (by simp)
  have hs4 := hs (pt (-1) R) (pt (1+ε) (R+ε)) (by simp)
  dsimp only
  constructor <;> linarith [hb.1, hb.2, hs1, hs2, hs3, hs4]

end ParetoPeeling
