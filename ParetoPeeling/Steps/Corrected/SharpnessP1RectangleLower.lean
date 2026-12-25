import ParetoPeeling.Steps.Corrected.SharpnessP1CoreBound

/-! # Scaled lower bounds for chains in rectangles -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ParetoPeeling

universe u

/-- A closed rectangle contained in a bounded measurable domain has the
rectangle-area chain lower bound for constant-density clouds. -/
theorem sharpnessP1_rectangle_chain_scaled_lower (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (a b : Plane) (ha : a 0 < b 0) (hb : a 1 < b 1) (hsub : rect a b ⊆ U)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) - ε ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ rect a b)).toNat : ℝ) := by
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
  have hdens : IsAdmissibleDensity U (fun _ => 1) := by
    refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ
      (by simpa only [mul_one] using hdens.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by simpa only [inter_univ] using hω
  have h := prop31FixedBoxLowerStep_of_input hI prop31PoissonExistenceStep_holds
    prop31LowerComparisonStep_holds f hf0 hfL Ω P X hX' a b 1 ε ha hb
    (by norm_num) hε (fun x hx => by simp [f, hsub hx])
  filter_upwards [h, hfin] with ω hω hωfin
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  simp only [one_mul] at hn
  have hlt : longestChain (X n ω ∩ rect a b) ≠ ⊤ := by
    have hle : longestChain (X n ω ∩ rect a b) ≤ (X n ω ∩ rect a b).encard :=
      iSup_le fun _ => iSup_le fun hS => iSup_le fun _ => Set.encard_le_encard hS
    exact (hle.trans_lt ((hωfin n).subset inter_subset_left).encard_lt_top).ne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt
  rw [← hk] at hn ⊢
  simp only [ENat.toNat_coe, ENat.toENNReal_coe] at hn ⊢
  by_cases hcoef : 0 ≤ 2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) - ε
  · have hn' := ENNReal.toReal_mono (by simp : (k : ℝ≥0∞) ≠ ⊤) hn
    have hprod : 0 ≤ (2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) - ε) * Real.sqrt n :=
      mul_nonneg hcoef (Real.sqrt_nonneg _)
    simp only [ENNReal.toReal_ofReal hprod, ENNReal.toReal_natCast] at hn'
    have hp := Prop43Refutation.rpow_neg_half_mul_sqrt hn1
    have hnonneg : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc
      2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) - ε =
          (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) - ε) * Real.sqrt n) := by
          rw [mul_comm (2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) - ε), ← mul_assoc, hp, one_mul]
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_left hn' hnonneg
  · exact (le_of_not_ge hcoef).trans (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg k))

end ParetoPeeling
