import ParetoPeeling.Steps.Thm81.Stationarity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Poisson.Basic

/-! Integrability of the finite-intensity point count. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ParetoPeeling.HigherDim

/-- The identity random variable has finite expectation under any Poisson law. -/
theorem integrable_natCast_poisson (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have hsum := (Real.summable_pow_div_factorial (2 * (r : ℝ))).mul_left (Real.exp (-(r : ℝ)))
  refine hsum.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hr : 0 ≤ (r : ℝ) ^ n / (n.factorial : ℝ) := by positivity
  have he : 0 ≤ Real.exp (-(r : ℝ)) := (Real.exp_pos _).le
  calc
    _ = Real.exp (-(r : ℝ)) * (((r : ℝ) ^ n / (n.factorial : ℝ)) * n) := by ring
    _ ≤ Real.exp (-(r : ℝ)) * (((r : ℝ) ^ n / (n.factorial : ℝ)) * 2 ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hr) he
    _ = _ := by rw [mul_pow]; ring

/-- The count in a finite-intensity measurable set is integrable. -/
theorem poisson_integrable_count {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) {B : Set (Space d)}
    (hB : MeasurableSet B) (hfin : μ B < ∞) :
    Integrable (fun ω => ((X ω ∩ B).encard.toNat : ℝ)) P := by
  let f : ℕ∞ → ℝ := fun n => (n.toNat : ℝ)
  have hf : Integrable f ((poissonMeasure (μ B).toNNReal).map ((↑) : ℕ → ℕ∞)) := by
    rw [integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable)
      (Measurable.of_discrete.aemeasurable)]
    simpa [f, Function.comp_def] using integrable_natCast_poisson (μ B).toNNReal
  have hlaw := hX.hasLaw_encard_inter B hB hfin
  rw [← hlaw.map_eq] at hf
  exact (integrable_map_measure (Measurable.of_discrete.aestronglyMeasurable)
    hlaw.aemeasurable).mp hf

/-- A measurable longest-chain length is integrable on every finite-intensity set. -/
theorem poisson_integrable_coneLongestChain {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (K B : Set (Space d))
    (hB : MeasurableSet B) (hfin : μ B < ∞)
    (hmeas : AEStronglyMeasurable (fun ω =>
      ((coneLongestChain K (X ω ∩ B)).toNat : ℝ)) P) :
    Integrable (fun ω => ((coneLongestChain K (X ω ∩ B)).toNat : ℝ)) P := by
  apply (poisson_integrable_count hX hB hfin).mono_nonneg hmeas
  · exact Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _
  · filter_upwards [poisson_ae_finite_inter hX hB hfin] with ω hfinite
    have hle : coneLongestChain K (X ω ∩ B) ≤ (X ω ∩ B).encard := by
      rw [coneLongestChain_eq_chainHeight]
      exact Set.chainHeight_le_encard _ _
    have htop : (X ω ∩ B).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr hfinite
    exact_mod_cast ENat.toNat_le_toNat hle htop

/-- A measurable chain length is integrable if its region lies in a finite-intensity set. -/
theorem poisson_integrable_coneLongestChain_of_subset {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set (Space d)} {μ : Measure (Space d)}
    (hX : IsPoissonPointProcess P X μ) (K B C : Set (Space d))
    (hsub : B ⊆ C) (hC : MeasurableSet C) (hfin : μ C < ∞)
    (hmeas : AEStronglyMeasurable (fun ω =>
      ((coneLongestChain K (X ω ∩ B)).toNat : ℝ)) P) :
    Integrable (fun ω => ((coneLongestChain K (X ω ∩ B)).toNat : ℝ)) P := by
  apply (poisson_integrable_count hX hC hfin).mono_nonneg hmeas
  · exact Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _
  · filter_upwards [poisson_ae_finite_inter hX hC hfin] with ω hfinite
    have hle : coneLongestChain K (X ω ∩ B) ≤ (X ω ∩ C).encard := by
      rw [coneLongestChain_eq_chainHeight]
      exact (Set.chainHeight_le_encard _ _).trans
        (Set.encard_le_encard (Set.inter_subset_inter_right _ hsub))
    have htop : (X ω ∩ C).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr hfinite
    exact_mod_cast ENat.toNat_le_toNat hle htop

/-- Expectation concatenation follows once the three chain lengths are measurable. -/
theorem poisson_expected_chain_concatenation_of_measurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (Space d)}
    (h : IsPoissonPointProcess P X (volume : Measure (Space d)))
    (k : Fin d) (s : Bool) (q r : Space d)
    (hq : q ∈ linfCone k s) (hr : r ∈ linfCone k s)
    (hleft : AEStronglyMeasurable (fun ω => ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ)) P)
    (hright : AEStronglyMeasurable (fun ω => ((coneLongestChain (linfCone k s)
      (X ω ∩ {x | x - q ∈ coneInterval (linfCone k s) r})).toNat : ℝ)) P)
    (hfull : AEStronglyMeasurable (fun ω => ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) (q + r))).toNat : ℝ)) P) :
    (∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) q)).toNat : ℝ) ∂P) +
    (∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ {x | x - q ∈ coneInterval (linfCone k s) r})).toNat : ℝ) ∂P) ≤
    ∫ ω, ((coneLongestChain (linfCone k s)
      (X ω ∩ coneInterval (linfCone k s) (q + r))).toNat : ℝ) ∂P := by
  let K := linfCone k s
  let C := coneInterval K (q + r)
  have hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := fun _ hx _ hy => linfCone_add_mem k s hx hy
  have hsub := coneInterval_consecutive_subset K hadd q r hq hr
  have hC : MeasurableSet C := (isClosed_coneInterval_linf k s (q + r)).measurableSet
  have hfin : volume C < ∞ := (isBounded_coneInterval_linf k s (q + r)).measure_lt_top
  exact poisson_linf_expected_chain_concatenation h k s q r hq hr
    (poisson_integrable_coneLongestChain_of_subset h K _ C (subset_union_left.trans hsub) hC hfin hleft)
    (poisson_integrable_coneLongestChain_of_subset h K _ C (subset_union_right.trans hsub) hC hfin hright)
    (poisson_integrable_coneLongestChain h K C hC hfin hfull)

end ParetoPeeling.HigherDim
