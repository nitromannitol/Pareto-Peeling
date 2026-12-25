import ParetoPeeling.Steps.Corrected.SharpnessP1ConstantRestriction
import ParetoPeeling.Steps.Corrected.SharpnessP1WallInterior

/-! # Wall growth for the smooth sharpness density -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Pointwise

namespace ParetoPeeling

universe u

/-- A constant-intensity region of the smooth cloud inherits the uniform
rational-box height lower bound. -/
theorem sharpnessP1_smooth_restricted_box_growth :
    ∃ c : ℝ, 0 < c ∧
    ∀ (U V : Set Plane) (ε η R D : ℝ), 0 < ε → IsOpen V →
      Bornology.IsBounded V → V ⊆ U →
      V ⊆ sharpnessCore R ∪ sharpnessWallPlus D ∪ sharpnessWallMinus D →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n)
        (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x)) →
      ∀ᵐ ω ∂P, ∀ x₀ ∈ rationalPoints, ∀ a : ℚ, 0 < a →
        x₀ +ᵥ rect (pt (-a) (-a)) (pt a a) ⊆ V →
        ∀ᶠ n : ℕ in atTop,
          c * (a : ℝ) ≤ rescaledHeight Lemma23Counterexample.ellOne n (X n ω ∩ V) x₀ := by
  obtain ⟨c, hc, hgrowth⟩ := sharpnessP1_constant_density_box_growth.{u}
  refine ⟨c, hc, ?_⟩
  intro U V ε η R D hε hV hVb hVU hcore Ω _ P _ X hX
  have hY : ∀ n, IsPoissonPointProcess P (fun ω => X n ω ∩ V)
      (poissonIntensity V fun _ => (n : ℝ)) := fun n =>
    sharpnessP1_smoothDensity_poisson_restrict hε (hX n) hV.measurableSet hVU hcore
  exact hgrowth V hV hVb Ω P (fun n ω => X n ω ∩ V) hY

/-- The two wall heights grow linearly in their width for the smooth cloud,
provided the domain contains the wall interiors. -/
theorem sharpnessP1_smooth_two_wall_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ (U : Set Plane) (ε η R : ℝ) (D : ℚ),
      0 < ε → 0 < η → η ≤ 1 → 2 < R → 8 * (R + 1) < (D : ℝ) →
      Bornology.IsBounded U → sharpnessP1_wallOpenPlus D ⊆ U →
      sharpnessP1_wallOpenMinus D ⊆ U →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n)
        (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x)) →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        c * ((D : ℝ) / 4) ≤ rescaledHeight Lemma23Counterexample.ellOne n
          (X n ω ∩ sharpnessWallPlus D) (pt (-(5 * (D : ℝ) / 2)) (5 * (D : ℝ) / 2)) ∧
        c * ((D : ℝ) / 4) ≤ rescaledHeight Lemma23Counterexample.ellOne n
          (X n ω ∩ sharpnessWallMinus D) (pt (5 * (D : ℝ) / 2) (-(5 * (D : ℝ) / 2))) := by
  obtain ⟨c, hc, hgrowth⟩ := sharpnessP1_smooth_restricted_box_growth.{u}
  refine ⟨c, hc, ?_⟩
  intro U ε η R D hε hη hη1 hR hD hUb hpU hmU Ω _ P _ X hX
  have hDr : (0 : ℝ) < D := by linarith
  have hDq : (0 : ℚ) < D := by exact_mod_cast hDr
  have hp := sharpnessP1_wallOpenPlus_properties (R := R) hDr
  have hm := sharpnessP1_wallOpenMinus_properties (R := R) hDr
  have hpb : Bornology.IsBounded (sharpnessP1_wallOpenPlus D) := hUb.subset hpU
  have hmb : Bornology.IsBounded (sharpnessP1_wallOpenMinus D) := hUb.subset hmU
  have hplus := hgrowth U _ ε η R D hε hp.1 hpb hpU
    (fun x hx => Or.inl (Or.inr (hp.2.1 hx))) Ω P X hX
  have hminus := hgrowth U _ ε η R D hε hm.1 hmb hmU
    (fun x hx => Or.inr (hm.2.1 hx)) Ω P X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have hh := (hX n).ae_finite_inter MeasurableSet.univ
      ((sharpnessP1_smoothDensity_admissible U hη hη1).poissonIntensity_lt_top hUb n univ)
    simpa only [inter_univ] using hh
  have hqp : pt (-(5 * (D : ℝ) / 2)) (5 * (D : ℝ) / 2) ∈ rationalPoints := by
    refine ⟨-(5 * D / 2), 5 * D / 2, ?_⟩
    simp
  have hqm : pt (5 * (D : ℝ) / 2) (-(5 * (D : ℝ) / 2)) ∈ rationalPoints := by
    refine ⟨5 * D / 2, -(5 * D / 2), ?_⟩
    simp
  filter_upwards [hplus, hminus, hfin] with ω hplus hminus hfin
  have hpa := hplus _ hqp (D / 4) (by positivity) (sharpnessP1_wallPlus_square hDq)
  have hma := hminus _ hqm (D / 4) (by positivity) (sharpnessP1_wallMinus_square hDq)
  filter_upwards [hpa, hma] with n hpa hma
  simp only [Rat.cast_div, Rat.cast_ofNat] at hpa hma
  refine ⟨hpa.trans ?_, hma.trans ?_⟩
  · exact sharpnessP1_rescaledHeight_mono_cloud _ _ (inter_subset_inter_right _ hp.2.1)
      ((hfin n).subset inter_subset_left) _
  · exact sharpnessP1_rescaledHeight_mono_cloud _ _ (inter_subset_inter_right _ hm.2.1)
      ((hfin n).subset inter_subset_left) _

end ParetoPeeling
