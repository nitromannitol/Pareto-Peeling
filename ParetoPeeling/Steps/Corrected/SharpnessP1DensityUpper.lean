import ParetoPeeling.Steps.Corrected.SharpnessP1RectangleUpper
import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothDensity

/-! # Chain upper bounds for nonconstant densities -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ParetoPeeling

universe u

/-- A domain restriction can be represented by an indicator density on the
whole plane. -/
theorem sharpnessP1_poissonIntensity_indicator_density (U : Set Plane)
    (hU : MeasurableSet U) (f : Plane → ℝ) (c : ℝ) :
    poissonIntensity U (fun x => c * f x) =
      poissonIntensity univ (fun x => c * U.indicator f x) := by
  simp only [poissonIntensity, Measure.restrict_univ]
  have heq : (fun x : Plane => ENNReal.ofReal (c * U.indicator f x)) =
      U.indicator (fun x => ENNReal.ofReal (c * f x)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [heq, withDensity_indicator hU]

/-- On a measurable subset where a bounded continuous density is at most `c`,
the asymptotic chain upper bound uses `c` and the enclosing rectangle area. -/
theorem sharpnessP1_density_chain_scaled_upper (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (f : Plane → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (a b : Plane) (ha : a 0 < b 0) (hb : a 1 < b 1)
    (S : Set Plane) (hS : MeasurableSet S) (hsub : S ⊆ rect a b)
    (c : ℝ) (hc : 0 < c) (hfc : ∀ x ∈ S, f x ≤ c)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * f x))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ S)).toNat : ℝ) ≤
        2 * Real.sqrt (c * ((b 0 - a 0) * (b 1 - a 1))) + ε := by
  let g : Plane → ℝ := U.indicator f
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ U <;> simp [g, hx, hf0]
  have hg1 : ∀ x, g x ≤ 1 := by
    intro x
    by_cases hx : x ∈ U <;> simp [g, hx, hf1]
  have hgL : ∀ K : Set Plane, IsCompact K → MemLp g ⊤ (volume.restrict K) := by
    intro K _
    apply memLp_top_of_bound ((hf.measurable.indicator hU).aestronglyMeasurable) 1
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hg1 x
  have hX' : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity univ fun x => (n : ℝ) * g x) := by
    intro n
    rw [← sharpnessP1_poissonIntensity_indicator_density U hU f n]
    exact hX n
  have h := prop31FixedSetUpperStep_of_input hI prop31PoissonExistenceStep_holds
    prop31UpperComparisonStep_holds g hg0 hgL Ω P X hX' a b c ε ha hb hc hε S hS hsub
    ((ae_restrict_mem hS).mono fun x hx => by
      by_cases hxU : x ∈ U
      · simpa [g, hxU] using hfc x hx
      · simp [g, hxU, hc.le])
  filter_upwards [h] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  generalize hchain : longestChain (X n ω ∩ S) = L at hn ⊢
  induction L using ENat.recTopCoe with
  | top => simp only [ENat.toENNReal_top, top_le_iff, ENNReal.ofReal_ne_top] at hn
  | coe k =>
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    have hnonneg : 0 ≤ (2 * Real.sqrt (c * ((b 0 - a 0) * (b 1 - a 1))) + ε) * Real.sqrt n := by positivity
    simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hnonneg, ENat.toNat_coe] at hr ⊢
    have hp := Prop43Refutation.rpow_neg_half_mul_sqrt hn1
    have hscale : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ≤
          (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((2 * Real.sqrt (c * ((b 0 - a 0) * (b 1 - a 1))) + ε) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hr hscale
      _ = _ := by
        rw [mul_comm (2 * Real.sqrt (c * ((b 0 - a 0) * (b 1 - a 1))) + ε), ← mul_assoc, hp, one_mul]

/-- The part of a smooth sharpness cloud in its background-density region
has chain growth controlled by the square root of the background density. -/
theorem sharpnessP1_smooth_background_chain_scaled_upper (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (ε η R D : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (a b : Plane) (ha : a 0 < b 0) (hb : a 1 < b 1)
    (S : Set Plane) (hS : MeasurableSet S) (hsub : S ⊆ rect a b)
    (hbackground : ∀ x ∈ S, sharpnessP1_smoothDensity ε η R D x = η)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ S)).toNat : ℝ) ≤
        2 * Real.sqrt (η * ((b 0 - a 0) * (b 1 - a 1))) + δ := by
  apply sharpnessP1_density_chain_scaled_upper hI U hU _
    (sharpnessP1_smoothDensity_contDiff ε η R D).continuous
    (fun x => hη.le.trans (sharpnessP1_smoothDensity_bounds hη1 x).1)
    (fun x => (sharpnessP1_smoothDensity_bounds hη1 x).2)
    a b ha hb S hS hsub η hη (fun x hx => (hbackground x hx).le) Ω P X hX δ hδ

end ParetoPeeling
