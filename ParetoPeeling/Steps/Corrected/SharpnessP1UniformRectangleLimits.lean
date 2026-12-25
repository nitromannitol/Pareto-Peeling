import ParetoPeeling.Steps.Corrected.SharpnessP1RationalLimits
import ParetoPeeling.Steps.Corrected.SharpnessP1RationalBrackets

/-! # Uniform rectangle-chain limits -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ParetoPeeling

universe u

/-- The two local rectangle-chain profiles converge uniformly on every
compact subset of the local ball, simultaneously almost surely. -/
theorem sharpnessP1_ae_uniform_rectangle_limits (hI : LongestChainBoxInput)
    (R : ℝ) (D : ℚ) (hR : 2 < R) (hD : 8 * (R + 1) < (D : ℝ))
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity (sharpnessOrderHull (sharpnessSource R D)) fun _ => (n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K →
      K ⊆ Metric.ball (0 : Plane) (1 / 4 : ℝ) →
      TendstoUniformlyOn (fun (n : ℕ) x => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧
          -1 < z 1 ∧ z 1 < x 1})).toNat : ℝ))
        (fun x => 2 * Real.sqrt ((R + x 0) * (1 + x 1))) atTop K ∧
      TendstoUniformlyOn (fun (n : ℕ) x => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (X n ω ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧
          x 1 < z 1 ∧ z 1 < R})).toNat : ℝ))
        (fun x => 2 * Real.sqrt ((1 - x 0) * (R - x 1))) atTop K := by
  let U := sharpnessOrderHull (sharpnessSource R D)
  have hUb : Bornology.IsBounded U := sharpnessOrderHull_isBounded _ (sharpnessSource_isBounded hR hD)
  have hdens : IsAdmissibleDensity U (fun _ => 1) := by
    refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ
      (by simpa only [mul_one] using hdens.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by simpa only [inter_univ] using hω
  filter_upwards [hfin, sharpnessP1_ae_rational_rectangle_limits hI R D hR hD Ω P X hX] with ω hfin hrat
  have hfinite : ∀ n (S : Set Plane), S ⊆ X n ω → longestChain S ≠ ⊤ := by
    intro n S hS
    have hle : longestChain S ≤ S.encard :=
      iSup_le fun _ => iSup_le fun hA => iSup_le fun _ => Set.encard_le_encard hA
    exact (hle.trans_lt ((hfin n).subset hS).encard_lt_top).ne
  intro K hK hKb
  constructor
  · apply sharpnessP1_uniform_of_rational_monotone hK hKb _ _ (by fun_prop)
    · intro n a b h0 h1
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      apply Nat.cast_le.mpr
      apply ENat.toNat_le_toNat _ (hfinite n _ inter_subset_left)
      apply longestChain_mono
      rintro z ⟨hz, hz0, hz1, hz2, hz3⟩
      exact ⟨hz, hz0, lt_of_lt_of_le hz1 h0, hz2, lt_of_lt_of_le hz3 h1⟩
    · intro q r hq hr
      simpa only [pt_zero, pt_one] using (hrat q r hq hr).1
  · apply sharpnessP1_uniform_of_rational_antitone hK hKb _ _ (by fun_prop)
    · intro n a b h0 h1
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      apply Nat.cast_le.mpr
      apply ENat.toNat_le_toNat _ (hfinite n _ inter_subset_left)
      apply longestChain_mono
      rintro z ⟨hz, hz0, hz1, hz2, hz3⟩
      exact ⟨hz, lt_of_le_of_lt h0 hz0, hz1, lt_of_le_of_lt h1 hz2, hz3⟩
    · intro q r hq hr
      simpa only [pt_zero, pt_one] using (hrat q r hq hr).2

end ParetoPeeling
