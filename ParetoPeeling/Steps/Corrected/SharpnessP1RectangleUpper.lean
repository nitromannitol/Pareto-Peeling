import ParetoPeeling.Steps.Corrected.SharpnessP1CoreBound

/-! # Scaled upper bounds for chains in rectangles -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ParetoPeeling

universe u

/-- A measurable subset of a rectangle has the rectangle-area chain upper
bound for constant-density clouds on any measurable domain. -/
theorem sharpnessP1_rectangle_chain_scaled_upper (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U)
    (a b : Plane) (ha : a 0 < b 0) (hb : a 1 < b 1)
    (S : Set Plane) (hS : MeasurableSet S) (hsub : S ⊆ rect a b)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ S)).toNat : ℝ) ≤
        2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) + ε := by
  let f : Plane → ℝ := U.indicator (fun _ => 1)
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ U <;> simp [f, hx]
  have hfL : ∀ K : Set Plane, IsCompact K → MemLp f ⊤ (volume.restrict K) := by
    intro K hK
    exact (memLp_top_const (1 : ℝ)).indicator hU
  have hX' : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity univ fun x => (n : ℝ) * f x) := by
    intro n
    rw [← sharpnessP1_poissonIntensity_indicator U hU]
    exact hX n
  have h := prop31FixedSetUpperStep_of_input hI prop31PoissonExistenceStep_holds
    prop31UpperComparisonStep_holds f hf0 hfL Ω P X hX' a b 1 ε ha hb
    (by norm_num) hε S hS hsub
    (Filter.Eventually.of_forall (fun x => by
      by_cases hx : x ∈ U <;> simp [f, hx]))
  filter_upwards [h] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  simp only [one_mul] at hn
  generalize hchain : longestChain (X n ω ∩ S) = L at hn ⊢
  induction L using ENat.recTopCoe with
  | top => simp only [ENat.toENNReal_top, top_le_iff, ENNReal.ofReal_ne_top] at hn
  | coe k =>
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    have hnonneg : 0 ≤ (2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) + ε) * Real.sqrt n := by positivity
    simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hnonneg, ENat.toNat_coe] at hr ⊢
    have hp := Prop43Refutation.rpow_neg_half_mul_sqrt hn1
    have hnonneg' : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ≤
          (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) + ε) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hr hnonneg'
      _ = 2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) + ε := by
        rw [mul_comm (2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) + ε), ← mul_assoc, hp, one_mul]

end ParetoPeeling
