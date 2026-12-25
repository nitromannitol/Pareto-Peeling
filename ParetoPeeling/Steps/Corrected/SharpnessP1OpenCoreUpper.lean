import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothChainUpper

/-! # Ordered-chain bounds by the open core rectangles -/

open Set MeasureTheory ProbabilityTheory Filter

namespace ParetoPeeling

universe u

/-- Closed-core boundary contributions are bounded by the same transition
strips; the resulting estimates use the open core rectangle chains. -/
theorem sharpnessP1_smooth_open_core_chain_upper (hI : LongestChainBoxInput)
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
        8 * Real.sqrt (ε * (R+1+ε)) + 5*δ
      t * ((longestChain (X n ω ∩ {z : Plane | z 0 < q 0 ∧ z 1 < q 1})).toNat : ℝ) ≤
        t * ((longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < q 0 ∧ -1 < z 1 ∧ z 1 < q 1})).toNat : ℝ) + E ∧
      t * ((longestChain (X n ω ∩ {z : Plane | q 0 < z 0 ∧ q 1 < z 1})).toNat : ℝ) ≤
        t * ((longestChain (X n ω ∩ {z : Plane | q 0 < z 0 ∧ z 0 < 1 ∧ q 1 < z 1 ∧ z 1 < R})).toNat : ℝ) + E := by
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have h := (hX n).ae_finite_inter MeasurableSet.univ
      ((sharpnessP1_smoothDensity_admissible U hη hη1).poissonIntensity_lt_top hUb n univ)
    simpa only [inter_univ] using h
  have hupper := sharpnessP1_smooth_ordered_chain_upper hI U hU hUb ε η R D B
    hε hε1 hη hη1 hR hD hB hbox Ω P X hX δ hδ
  have hstrips := sharpnessP1_smooth_four_transition_bounds hI U hU ε η R D
    hε hη hη1 hR Ω P X hX δ hδ
  filter_upwards [hfin, hupper, hstrips] with ω hfin hupper hstrips
  filter_upwards [hupper, hstrips] with n hupper hs
  intro q hq0 hq1
  have hq0' := abs_lt.mp hq0
  have hq1' := abs_lt.mp hq1
  have ht : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hswcover : sharpnessCore R ∩ {z : Plane | z 0 < q 0 ∧ z 1 < q 1} ⊆
      {z : Plane | -R < z 0 ∧ z 0 < q 0 ∧ -1 < z 1 ∧ z 1 < q 1} ∪
      rect (pt (-R-ε) (-1-ε)) (pt (-R) 1) ∪
      rect (pt (-R-ε) (-1-ε)) (pt 1 (-1)) := by
    rintro z ⟨hz, hzq0, hzq1⟩
    simp only [sharpnessCore, mem_setOf_eq] at hz
    by_cases h0 : -R < z 0
    · by_cases h1 : -1 < z 1
      · exact Or.inl (Or.inl ⟨h0, hzq0, h1, hzq1⟩)
      · right
        simp only [rect, mem_setOf_eq, pt_zero, pt_one]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
    · left; right
      simp only [rect, mem_setOf_eq, pt_zero, pt_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  have hnecover : sharpnessCore R ∩ {z : Plane | q 0 < z 0 ∧ q 1 < z 1} ⊆
      {z : Plane | q 0 < z 0 ∧ z 0 < 1 ∧ q 1 < z 1 ∧ z 1 < R} ∪
      rect (pt 1 (-1)) (pt (1+ε) (R+ε)) ∪
      rect (pt (-1) R) (pt (1+ε) (R+ε)) := by
    rintro z ⟨hz, hzq0, hzq1⟩
    simp only [sharpnessCore, mem_setOf_eq] at hz
    by_cases h0 : z 0 < 1
    · by_cases h1 : z 1 < R
      · exact Or.inl (Or.inl ⟨hzq0, h0, hzq1, h1⟩)
      · right
        simp only [rect, mem_setOf_eq, pt_zero, pt_one]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
    · left; right
      simp only [rect, mem_setOf_eq, pt_zero, pt_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  have hsw := sharpnessP1_scaled_chain_le_of_cover (X n ω) _ _ _ (hfin n) hswcover _ ht
  have hne := sharpnessP1_scaled_chain_le_of_cover (X n ω) _ _ _ (hfin n) hnecover _ ht
  have hsw' := sharpnessP1_scaled_chain_le_of_cover (X n ω)
    ({z : Plane | -R < z 0 ∧ z 0 < q 0 ∧ -1 < z 1 ∧ z 1 < q 1} ∪
      rect (pt (-R-ε) (-1-ε)) (pt (-R) 1))
    {z : Plane | -R < z 0 ∧ z 0 < q 0 ∧ -1 < z 1 ∧ z 1 < q 1}
    (rect (pt (-R-ε) (-1-ε)) (pt (-R) 1)) (hfin n) subset_rfl _ ht
  have hne' := sharpnessP1_scaled_chain_le_of_cover (X n ω)
    ({z : Plane | q 0 < z 0 ∧ z 0 < 1 ∧ q 1 < z 1 ∧ z 1 < R} ∪
      rect (pt 1 (-1)) (pt (1+ε) (R+ε)))
    {z : Plane | q 0 < z 0 ∧ z 0 < 1 ∧ q 1 < z 1 ∧ z 1 < R}
    (rect (pt 1 (-1)) (pt (1+ε) (R+ε))) (hfin n) subset_rfl _ ht
  have hs1 := hs (pt (-R-ε) (-1-ε)) (pt (-R) 1) (by simp)
  have hs2 := hs (pt (-R-ε) (-1-ε)) (pt 1 (-1)) (by simp)
  have hs3 := hs (pt 1 (-1)) (pt (1+ε) (R+ε)) (by simp)
  have hs4 := hs (pt (-1) R) (pt (1+ε) (R+ε)) (by simp)
  have hu := hupper q hq0 hq1
  dsimp only at hu ⊢
  constructor <;> linarith

end ParetoPeeling
