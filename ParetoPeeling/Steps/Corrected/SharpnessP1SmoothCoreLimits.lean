import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothCore
import ParetoPeeling.Steps.Corrected.SharpnessP1UniformRectangleLimits

/-! # Core chain limits for the smooth sharpness cloud -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ParetoPeeling

universe u

/-- Both core rectangle chains converge at all rational queries on one
almost-sure event. -/
theorem sharpnessP1_smooth_rational_core_limits (hI : LongestChainBoxInput)
    (U : Set Plane) (ε η R D : ℝ) (hε : 0 < ε) (hR : 2 < R)
    (hcore : sharpnessCore R ⊆ U)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x)) :
    ∀ᵐ ω ∂P, ∀ q r : ℚ, |(q : ℝ)| < 1 / 3 → |(r : ℝ)| < 1 / 3 →
      Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < (q : ℝ) ∧
          -1 < z 1 ∧ z 1 < (r : ℝ)})).toNat : ℝ))
        atTop (𝓝 (2 * Real.sqrt ((R + (q : ℝ)) * (1 + (r : ℝ))))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (X n ω ∩ {z : Plane | (q : ℝ) < z 0 ∧ z 0 < 1 ∧
          (r : ℝ) < z 1 ∧ z 1 < R})).toNat : ℝ))
        atTop (𝓝 (2 * Real.sqrt ((1 - (q : ℝ)) * (R - (r : ℝ))))) := by
  refine ae_all_iff.2 fun q => ae_all_iff.2 fun r => ?_
  by_cases hq : |(q : ℝ)| < 1 / 3
  · by_cases hr : |(r : ℝ)| < 1 / 3
    · have hq' := abs_lt.mp hq
      have hr' := abs_lt.mp hr
      have hswsub : {z : Plane | -R < z 0 ∧ z 0 < (q : ℝ) ∧ -1 < z 1 ∧ z 1 < (r : ℝ)} ⊆ sharpnessCore R := by
        intro z hz
        exact ⟨hz.1.le, by linarith [hz.2.1], hz.2.2.1.le, by linarith [hz.2.2.2]⟩
      have hnesub : {z : Plane | (q : ℝ) < z 0 ∧ z 0 < 1 ∧ (r : ℝ) < z 1 ∧ z 1 < R} ⊆ sharpnessCore R := by
        intro z hz
        exact ⟨by linarith [hz.1], hz.2.1.le, by linarith [hz.2.2.1], hz.2.2.2.le⟩
      have hsw := sharpnessP1_smooth_core_rectangle_limit hI U ε η R D hε hcore (pt (-R) (-1))
        (pt q r) (by simp only [pt_zero]; linarith) (by simp only [pt_one]; linarith)
        (by simpa only [pt_zero, pt_one] using hswsub) Ω P X hX
      have hne := sharpnessP1_smooth_core_rectangle_limit hI U ε η R D hε hcore (pt q r)
        (pt 1 R) (by simp only [pt_zero]; linarith) (by simp only [pt_one]; linarith)
        (by simpa only [pt_zero, pt_one] using hnesub) Ω P X hX
      filter_upwards [hsw, hne] with ω hsw hne
      intro _ _
      exact ⟨by simpa only [pt_zero, pt_one, sub_neg_eq_add, add_comm] using hsw,
        by simpa only [pt_zero, pt_one] using hne⟩
    · exact Filter.Eventually.of_forall (fun _ _ hr' => (hr hr').elim)
  · exact Filter.Eventually.of_forall (fun _ hq' => (hq hq').elim)

/-- Both core rectangle chains converge uniformly on compact subsets of the
local query ball, simultaneously almost surely. -/
theorem sharpnessP1_smooth_uniform_core_limits (hI : LongestChainBoxInput)
    (U : Set Plane) (hUb : Bornology.IsBounded U) (ε η R D : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) (hR : 2 < R)
    (hcore : sharpnessCore R ⊆ U)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x)) :
    ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K → K ⊆ Metric.ball (0 : Plane) (1 / 4 : ℝ) →
      TendstoUniformlyOn (fun (n : ℕ) x => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧
          -1 < z 1 ∧ z 1 < x 1})).toNat : ℝ))
        (fun x => 2 * Real.sqrt ((R + x 0) * (1 + x 1))) atTop K ∧
      TendstoUniformlyOn (fun (n : ℕ) x => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((longestChain (X n ω ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧
          x 1 < z 1 ∧ z 1 < R})).toNat : ℝ))
        (fun x => 2 * Real.sqrt ((1 - x 0) * (R - x 1))) atTop K := by
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ
      ((sharpnessP1_smoothDensity_admissible U hη hη1).poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by simpa only [inter_univ] using hω
  filter_upwards [hfin, sharpnessP1_smooth_rational_core_limits hI U ε η R D hε hR hcore Ω P X hX] with ω hfin hrat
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
