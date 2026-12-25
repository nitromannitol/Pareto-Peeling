import ParetoPeeling.Steps.Thm81.GlobalPeelingBound
import ParetoPeeling.Steps.Thm81.PositivePeelingLimit
import ParetoPeeling.Steps.Thm81.ExteriorLimits

/-! Real-valued upper and lower half-relaxed peeling limits. -/

open Set Filter MeasureTheory ProbabilityTheory Topology

namespace ParetoPeeling.HigherDim

/-- Bounded nonnegative sequences have real-valued, ordered half-relaxed
limits with the expected semicontinuity. -/
theorem real_halfRelaxedLimits_of_bounds {d : ℕ} (u : ℕ → Space d → ℝ) (C : ℝ)
    (hn : ∀ n x, 0 ≤ u n x)
    (hC : ∀ x, upperHalfRelaxedLimit u x ≤ (C : EReal)) :
    (∀ x, (((lowerHalfRelaxedLimit u x).toReal : ℝ) : EReal) = lowerHalfRelaxedLimit u x) ∧
    (∀ x, (((upperHalfRelaxedLimit u x).toReal : ℝ) : EReal) = upperHalfRelaxedLimit u x) ∧
    LowerSemicontinuous (fun x => (lowerHalfRelaxedLimit u x).toReal) ∧
    UpperSemicontinuous (fun x => (upperHalfRelaxedLimit u x).toReal) ∧
    (∀ x, 0 ≤ (lowerHalfRelaxedLimit u x).toReal) ∧
    (∀ x, (lowerHalfRelaxedLimit u x).toReal ≤ (upperHalfRelaxedLimit u x).toReal) ∧
    (∀ x, (upperHalfRelaxedLimit u x).toReal ≤ C) := by
  have hlo : ∀ x, (0 : EReal) ≤ lowerHalfRelaxedLimit u x := lowerHalfRelaxedLimit_nonneg hn
  have hle : ∀ x, lowerHalfRelaxedLimit u x ≤ upperHalfRelaxedLimit u x :=
    lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit u
  have hcl : ∀ x, (((lowerHalfRelaxedLimit u x).toReal : ℝ) : EReal) = lowerHalfRelaxedLimit u x :=
    fun x => EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) ((hle x).trans (hC x)))
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot (hlo x))
  have hcu : ∀ x, (((upperHalfRelaxedLimit u x).toReal : ℝ) : EReal) = upperHalfRelaxedLimit u x :=
    fun x => EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hC x))
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot ((hlo x).trans (hle x)))
  refine ⟨hcl, hcu, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hy
    have h : (y : EReal) < lowerHalfRelaxedLimit u x := by rw [← hcl]; exact EReal.coe_lt_coe_iff.mpr hy
    filter_upwards [lowerSemicontinuous_lowerHalfRelaxedLimit u x (y : EReal) h] with z hz
    exact EReal.coe_lt_coe_iff.mp (by simpa only [hcl] using hz)
  · intro x y hy
    have h : upperHalfRelaxedLimit u x < (y : EReal) := by rw [← hcu]; exact EReal.coe_lt_coe_iff.mpr hy
    filter_upwards [upperSemicontinuous_upperHalfRelaxedLimit u x (y : EReal) h] with z hz
    exact EReal.coe_lt_coe_iff.mp (by simpa only [hcu] using hz)
  · intro x
    exact EReal.coe_le_coe_iff.mp (by simpa only [hcl, EReal.coe_zero] using hlo x)
  · intro x
    exact EReal.coe_le_coe_iff.mp (by simpa only [hcl, hcu] using hle x)
  · intro x
    exact EReal.coe_le_coe_iff.mp (by simpa only [hcu] using hC x)

/-- On one probability-one event the real half-relaxed peeling limits are
ordered and bounded, the lower limit is positive in the domain and has the
finite-witness property, and both have their natural semicontinuity. -/
theorem poisson_exists_ae_real_peeling_limits {d : ℕ} (i : Fin d) (s : Bool)
    {U : Set (Space d)} (hU : IsOpen U) (hbd : Bornology.IsBounded U)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set (Space d))
    (hX : ∀ n, 1 ≤ n → IsPoissonPointProcess P (X n) (poissonIntensity U n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P,
      let u := fun n => rescaledHeight linfNorm n (X n ω)
      let c := fun x => (lowerHalfRelaxedLimit u x).toReal
      let a := fun x => (upperHalfRelaxedLimit u x).toReal
      (∀ x, (c x : EReal) = lowerHalfRelaxedLimit u x) ∧
      (∀ x, (a x : EReal) = upperHalfRelaxedLimit u x) ∧
      LowerSemicontinuous c ∧ UpperSemicontinuous a ∧
      (∀ x, 0 ≤ c x) ∧ (∀ x, c x ≤ a x) ∧ (∀ x, a x ≤ C) ∧
      (∀ x ∈ U, 0 < c x) ∧ HasFiniteWitnessProperty c := by
  obtain ⟨C, hC, hbound⟩ := poisson_exists_ae_upperPeelingLimit_bounded i s hU hbd X hX
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, poisson_ae_lowerHalfRelaxedLimit_positive i X hU hbd hX,
    poisson_ae_all_finite_subset hU hbd X hX] with ω hb hp hf
  let u := fun n => rescaledHeight linfNorm n (X n ω)
  have hn : ∀ n x, 0 ≤ u n x := by
    intro n x
    dsimp [u, rescaledHeight, heightReal]
    positivity
  obtain ⟨hcl, hcu, hlsc, husc, hnonneg, hle, hub⟩ := real_halfRelaxedLimits_of_bounds u C hn hb
  refine ⟨hcl, hcu, hlsc, husc, hnonneg, hle, hub, ?_, ?_⟩
  · intro x hx
    have hh : (0 : EReal) < lowerHalfRelaxedLimit u x := hp x hx
    rw [← hcl x] at hh
    exact EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_zero] using hh)
  · apply lowerPeelingLimit_hasFiniteWitnessProperty i (fun n => X n ω) _ ?_ hcl
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hf n hn).1

end ParetoPeeling.HigherDim
