import ParetoPeeling.Steps.Corrected.SharpnessP1RectangleUpper
import ParetoPeeling.Steps.Corrected.SharpnessP1RectangleLower

/-! # Pointwise limits from fixed-rectangle bounds -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ParetoPeeling

universe u

/-- A measurable region whose inner and outer rectangles have asymptotically
matching areas has the corresponding almost-sure chain limit. -/
theorem sharpnessP1_chain_limit_of_rectangle_approximation (hI : LongestChainBoxInput)
    (U S : Set Plane) (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (hS : MeasurableSet S) (L : ℝ)
    (happrox : ∀ δ > 0, ∃ a b c d : Plane,
      a 0 < b 0 ∧ a 1 < b 1 ∧ c 0 < d 0 ∧ c 1 < d 1 ∧
      S ⊆ rect a b ∧ rect c d ⊆ S ∧ rect c d ⊆ U ∧
      |2 * Real.sqrt ((b 0 - a 0) * (b 1 - a 1)) - L| < δ ∧
      |2 * Real.sqrt ((d 0 - c 0) * (d 1 - c 1)) - L| < δ)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Set Plane)
    (hX : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((longestChain (X n ω ∩ S)).toNat : ℝ)) atTop (𝓝 L) := by
  have hdens : IsAdmissibleDensity U (fun _ => 1) := by
    refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := ae_all_iff.2 fun n =>
    ((hX n).ae_finite_inter MeasurableSet.univ
      (by simpa only [mul_one] using hdens.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by simpa only [inter_univ] using hω
  have hevent : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ S)).toNat : ℝ) - L| <
        3 / (k + 1 : ℝ) := by
    intro k
    let δ : ℝ := 1 / (k + 1 : ℝ)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hsout, hsin, hsub, hout, hin⟩ := happrox δ hδ
    have hup := sharpnessP1_rectangle_chain_scaled_upper hI U hU a b ha hb S hS hsout Ω P X hX δ hδ
    have hlo := sharpnessP1_rectangle_chain_scaled_lower hI U hU hUb c d hc hd hsub Ω P X hX δ hδ
    filter_upwards [hup, hlo, hfin] with ω hup hlo hfin
    filter_upwards [hup, hlo] with n hupper hlower
    have hne : longestChain (X n ω ∩ S) ≠ ⊤ := by
      have hle : longestChain (X n ω ∩ S) ≤ (X n ω ∩ S).encard :=
        iSup_le fun _ => iSup_le fun hA => iSup_le fun _ => Set.encard_le_encard hA
      exact (hle.trans_lt ((hfin n).subset inter_subset_left).encard_lt_top).ne
    have hchain := ENat.toNat_le_toNat (longestChain_mono (inter_subset_inter_right (X n ω) hsin)) hne
    have hchain' : ((longestChain (X n ω ∩ rect c d)).toNat : ℝ) ≤
        ((longestChain (X n ω ∩ S)).toNat : ℝ) := by exact_mod_cast hchain
    have hscale : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hcomp := mul_le_mul_of_nonneg_left hchain' hscale
    rw [abs_lt] at hout hin ⊢
    dsimp [δ] at *
    simp only [div_eq_mul_inv, one_mul] at hδ hout hin hupper hlower ⊢
    constructor <;> linarith [hout.1, hout.2, hin.1, hin.2]
  filter_upwards [ae_all_iff.2 hevent] with ω hω
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  simp only [Real.dist_eq]
  have hsmall : 3 / (k + 1 : ℝ) < ε := by
    simp only [div_eq_mul_inv, one_mul] at hk ⊢
    linarith
  exact h.trans hsmall

end ParetoPeeling
