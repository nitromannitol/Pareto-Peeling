import ParetoPeeling.Steps.Corrected.SharpnessP1CoreBound
import ParetoPeeling.Proofs.Sec4.Prop43Refutation

/-! # Quantitative box growth inside a wall -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Pointwise

namespace ParetoPeeling
open Prop43Refutation Lemma23Counterexample

universe u

/-- A constant-density Poisson cloud has an almost-sure height gain proportional
to the half-side of every rational square contained in its domain. -/
theorem sharpnessP1_constant_density_box_growth :
    ∃ c : ℝ, 0 < c ∧
    ∀ (U : Set Plane), IsOpen U → Bornology.IsBounded U →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ))) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, ∀ a : ℚ, 0 < a →
        x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆ U →
        ∀ᶠ n : ℕ in atTop,
          c * (a : ℝ) ≤ rescaledHeight Lemma23Counterexample.ellOne n (X n ω) x₀ := by
  obtain ⟨ρ, hρ, h74⟩ :=
    lemma74.{u} (lemma62 thm21) thm21 ellOne cornerUR cornerUR_mem flatCone_cornerUR
  refine ⟨ρ 1, hρ 1 one_pos, ?_⟩
  intro U hU hUb Ω _ P _ X hX
  have hf : IsAdmissibleDensity U (fun _ => 1) := by
    refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
  have hX' : ∀ n, IsPoissonPointProcess P (X n)
      (poissonIntensity U fun _ => (n : ℝ) * (1 : ℝ)) := by simpa using hX
  filter_upwards [h74 U (fun _ => 1) hU hUb hf Ω P X hX'] with ω hω
  intro x₀ hx₀ a ha hbox
  have hbox' : x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆
      {x : Plane | x ∈ U ∧ (1 : ℝ) / 2 < 1} := by
    intro x hx
    exact ⟨hbox hx, by norm_num⟩
  have m1 : (pt 1 1 : Plane) ∈ interior (ellOne.flatCone cornerUR) :=
    mem_interior_flatCone_cornerUR (by simp) (by simp)
  have m2 : (pt 1 (-1) : Plane) ∈ -interior (ellOne.facetCone cornerUR) := by
    rw [Set.mem_neg]; exact mem_interior_facetCone_cornerUR (by simp) (by simp)
  have m3 : (pt (-1) 1 : Plane) ∈ interior (ellOne.facetCone cornerUR) :=
    mem_interior_facetCone_cornerUR (by simp) (by simp)
  have m4 : (pt (-1) (-1) : Plane) ∈ -interior (ellOne.flatCone cornerUR) := by
    rw [Set.mem_neg]; exact mem_interior_flatCone_cornerUR (by simp) (by simp)
  filter_upwards [hω x₀ hx₀ a ha hbox' _ _ _ _ (Set.vadd_mem_vadd_set m1)
    (Set.vadd_mem_vadd_set m2) (Set.vadd_mem_vadd_set m3) (Set.vadd_mem_vadd_set m4),
    eventually_ge_atTop 1] with n hn hn1
  have hheight : ρ 1 * (a : ℝ) * Real.sqrt n ≤ heightReal ellOne (X n ω) x₀ := by
    have hmin := le_min
      (le_min (heightReal_nonneg' (X n ω) ((x₀ + pt a a) +ᵥ pt 1 1))
        (heightReal_nonneg' (X n ω) ((x₀ + pt a (-a)) +ᵥ pt 1 (-1))))
      (le_min (heightReal_nonneg' (X n ω) ((x₀ + pt (-a) a) +ᵥ pt (-1) 1))
        (heightReal_nonneg' (X n ω) ((x₀ + pt (-a) (-a)) +ᵥ pt (-1) (-1))))
    linarith
  have hscale : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h := mul_le_mul_of_nonneg_left hheight hscale
  have hpow := rpow_neg_half_mul_sqrt hn1
  change ρ 1 * (a : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * heightReal ellOne (X n ω) x₀
  have heq : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ρ 1 * (a : ℝ) * Real.sqrt n) =
      ρ 1 * (a : ℝ) := by
    calc
      _ = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt n) * (ρ 1 * (a : ℝ)) := by ring
      _ = _ := by rw [hpow, one_mul]
  rw [heq] at h
  exact h

/-- Box growth also applies to the restriction of a cloud to an open wall
interior inside its domain. -/
theorem sharpnessP1_restricted_box_growth :
    ∃ c : ℝ, 0 < c ∧
    ∀ (U V : Set Plane), MeasurableSet U → IsOpen V → Bornology.IsBounded V → V ⊆ U →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n) (poissonIntensity U fun _ => (n : ℝ))) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, ∀ a : ℚ, 0 < a →
        x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆ V →
        ∀ᶠ n : ℕ in atTop,
          c * (a : ℝ) ≤ rescaledHeight ellOne n (X n ω ∩ V) x₀ := by
  obtain ⟨c, hc, hgrowth⟩ := sharpnessP1_constant_density_box_growth.{u}
  refine ⟨c, hc, ?_⟩
  intro U V hU hV hVb hVU Ω _ P _ X hX
  have hY : ∀ n, IsPoissonPointProcess P (fun ω => X n ω ∩ V)
      (poissonIntensity V fun _ => (n : ℝ)) := fun n =>
    sharpnessP1_poisson_restrict_domain (hX n) hV.measurableSet hVU
  exact hgrowth V hV hVb Ω P (fun n ω => X n ω ∩ V) hY

end ParetoPeeling
