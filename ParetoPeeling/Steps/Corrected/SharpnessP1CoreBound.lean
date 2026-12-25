import ParetoPeeling.Steps.Corrected.SharpnessP1Poisson
import ParetoPeeling.Proofs.Sec3.LongestChain

/-! # Almost-sure upper bound for the core chain -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ParetoPeeling

universe u

/-- The indicator density represents constant intensity restricted to a
measurable domain. -/
theorem sharpnessP1_poissonIntensity_indicator (U : Set Plane) (hU : MeasurableSet U)
    (c : ℝ) :
    poissonIntensity U (fun _ => c) =
      poissonIntensity univ (fun x => c * U.indicator (fun _ => (1 : ℝ)) x) := by
  simp only [poissonIntensity, Measure.restrict_univ]
  have heq : (fun x : Plane => ENNReal.ofReal (c * U.indicator (fun _ => (1 : ℝ)) x)) =
      U.indicator (fun _ => ENNReal.ofReal c) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [heq, withDensity_indicator hU]

/-- For a constant-density cloud on a measurable domain, the core chain has
an almost-sure eventual upper bound with its rectangle-area coefficient. -/
theorem sharpnessP1_core_chain_upper (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (R : ℝ) (hR : 2 < R)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (longestChain (X n ω ∩ sharpnessCore R) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 * Real.sqrt ((R + 1) * (R + 1)) + ε) * Real.sqrt n) := by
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
  have hcore : sharpnessCore R = rect (pt (-R) (-1)) (pt 1 R) := by
    ext x
    simp [sharpnessCore, rect]
  have hrect : MeasurableSet (sharpnessCore R) := by
    rw [hcore]
    simp only [rect, setOf_and]
    exact (measurableSet_le measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable).inter
      ((measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable
        measurable_const).inter
        ((measurableSet_le measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable).inter
          (measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.measurable
            measurable_const)))
  have h := prop31FixedSetUpperStep_of_input hI prop31PoissonExistenceStep_holds
    prop31UpperComparisonStep_holds f hf0 hfL Ω P X hX'
    (pt (-R) (-1)) (pt 1 R) 1 ε (by simp; linarith) (by simp; linarith)
    (by norm_num) hε (sharpnessCore R) hrect (by rw [hcore])
    (Filter.Eventually.of_forall (fun x => by
      by_cases hx : x ∈ U <;> simp [f, hx]))
  simpa only [pt_zero, pt_one, sub_neg_eq_add, mul_one, one_mul, add_comm] using h

/-- The core-chain upper bound in the real scaling used by the wall gap. -/
theorem sharpnessP1_core_chain_scaled_upper (hI : LongestChainBoxInput)
    (U : Set Plane) (hU : MeasurableSet U) (R : ℝ) (hR : 2 < R)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ sharpnessCore R)).toNat : ℝ) ≤
        2 * (R + 1) + ε := by
  filter_upwards [sharpnessP1_core_chain_upper hI U hU R hR Ω P X hX ε hε] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  have hs : Real.sqrt ((R + 1) * (R + 1)) = R + 1 := by
    rw [← sq, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
  rw [hs] at hn
  generalize hchain : longestChain (X n ω ∩ sharpnessCore R) = L at hn ⊢
  induction L using ENat.recTopCoe with
  | top => simp only [ENat.toENNReal_top, top_le_iff, ENNReal.ofReal_ne_top] at hn
  | coe k =>
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    have hnonneg : 0 ≤ (2 * (R + 1) + ε) * Real.sqrt n := by positivity
    simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hnonneg, ENat.toNat_coe] at hr ⊢
    have hp := Prop43Refutation.rpow_neg_half_mul_sqrt hn1
    have hnonneg' : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ≤
          (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 * (R + 1) + ε) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hr hnonneg'
      _ = 2 * (R + 1) + ε := by rw [mul_comm (2 * (R + 1) + ε), ← mul_assoc, hp, one_mul]

end ParetoPeeling
