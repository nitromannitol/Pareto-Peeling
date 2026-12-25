import ParetoPeeling.Steps.Corrected.SharpnessP1WallGrowth
import ParetoPeeling.Steps.Corrected.SharpnessP1WideDomain

/-! # Interior squares of the two distant walls -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Pointwise

namespace ParetoPeeling

/-- The open northwest wall. -/
def sharpnessP1_wallOpenPlus (D : ℝ) : Set Plane :=
  {x | -3 * D < x 0 ∧ x 0 < -2 * D ∧ 2 * D < x 1 ∧ x 1 < 3 * D}

/-- The open southeast wall. -/
def sharpnessP1_wallOpenMinus (D : ℝ) : Set Plane :=
  {x | 2 * D < x 0 ∧ x 0 < 3 * D ∧ -3 * D < x 1 ∧ x 1 < -2 * D}

/-- The open northwest wall is contained in both the source wall and its order hull. -/
theorem sharpnessP1_wallOpenPlus_properties {R D : ℝ} (hD : 0 < D) :
    IsOpen (sharpnessP1_wallOpenPlus D) ∧
      sharpnessP1_wallOpenPlus D ⊆ sharpnessWallPlus D ∧
      sharpnessP1_wallOpenPlus D ⊆ sharpnessOrderHull (sharpnessSource R D) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sharpnessP1_wallOpenPlus, setOf_and]
    exact (isOpen_lt continuous_const (continuous_coord 0)).inter
      ((isOpen_lt (continuous_coord 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_coord 1)).inter
        (isOpen_lt (continuous_coord 1) continuous_const)))
  · intro x hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  · intro x hx
    refine ⟨⟨pt (-3 * D) (2 * D), ?_, ?_, ?_⟩,
      ⟨pt (-2 * D) (3 * D), ?_, ?_, ?_⟩⟩
    all_goals try simp only [pt_zero, pt_one]
    · simp only [sharpnessSource, mem_union]
      left; left; right
      simp only [sharpnessWallPlus, mem_setOf_eq, pt_zero, pt_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · exact hx.1
    · exact hx.2.2.1
    · simp only [sharpnessSource, mem_union]
      left; left; right
      simp only [sharpnessWallPlus, mem_setOf_eq, pt_zero, pt_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · exact hx.2.1
    · exact hx.2.2.2

/-- The open southeast wall is contained in both the source wall and its order hull. -/
theorem sharpnessP1_wallOpenMinus_properties {R D : ℝ} (hD : 0 < D) :
    IsOpen (sharpnessP1_wallOpenMinus D) ∧
      sharpnessP1_wallOpenMinus D ⊆ sharpnessWallMinus D ∧
      sharpnessP1_wallOpenMinus D ⊆ sharpnessOrderHull (sharpnessSource R D) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sharpnessP1_wallOpenMinus, setOf_and]
    exact (isOpen_lt continuous_const (continuous_coord 0)).inter
      ((isOpen_lt (continuous_coord 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_coord 1)).inter
        (isOpen_lt (continuous_coord 1) continuous_const)))
  · intro x hx
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
  · intro x hx
    refine ⟨⟨pt (2 * D) (-3 * D), ?_, ?_, ?_⟩,
      ⟨pt (3 * D) (-2 * D), ?_, ?_, ?_⟩⟩
    all_goals try simp only [pt_zero, pt_one]
    · simp only [sharpnessSource, mem_union]
      left; right
      simp only [sharpnessWallMinus, mem_setOf_eq, pt_zero, pt_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · exact hx.1
    · exact hx.2.2.1
    · simp only [sharpnessSource, mem_union]
      left; right
      simp only [sharpnessWallMinus, mem_setOf_eq, pt_zero, pt_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · exact hx.2.1
    · exact hx.2.2.2

/-- The rational square of half-side `D/4` centered in the northwest wall
lies strictly inside that wall. -/
theorem sharpnessP1_wallPlus_square {D : ℚ} (hD : 0 < D) :
    pt (-(5 * (D : ℝ) / 2)) (5 * (D : ℝ) / 2) +ᵥ
        rect (pt (-((D / 4 : ℚ) : ℝ)) (-((D / 4 : ℚ) : ℝ)))
          (pt ((D / 4 : ℚ) : ℝ) ((D / 4 : ℚ) : ℝ)) ⊆ sharpnessP1_wallOpenPlus D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  rintro x ⟨z, hz, rfl⟩
  simp only [rect, mem_setOf_eq, pt_zero, pt_one, Rat.cast_div, Rat.cast_ofNat] at hz
  simp only [sharpnessP1_wallOpenPlus, mem_setOf_eq, vadd_eq_add, PiLp.add_apply,
    pt_zero, pt_one]
  rcases hz with ⟨h0, h1, h2, h3⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The analogous rational square in the southeast wall. -/
theorem sharpnessP1_wallMinus_square {D : ℚ} (hD : 0 < D) :
    pt (5 * (D : ℝ) / 2) (-(5 * (D : ℝ) / 2)) +ᵥ
        rect (pt (-((D / 4 : ℚ) : ℝ)) (-((D / 4 : ℚ) : ℝ)))
          (pt ((D / 4 : ℚ) : ℝ) ((D / 4 : ℚ) : ℝ)) ⊆ sharpnessP1_wallOpenMinus D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  rintro x ⟨z, hz, rfl⟩
  simp only [rect, mem_setOf_eq, pt_zero, pt_one, Rat.cast_div, Rat.cast_ofNat] at hz
  simp only [sharpnessP1_wallOpenMinus, mem_setOf_eq, vadd_eq_add, PiLp.add_apply,
    pt_zero, pt_one]
  rcases hz with ⟨h0, h1, h2, h3⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Rescaled finite-cloud height is monotone under inclusion of clouds. -/
theorem sharpnessP1_rescaledHeight_mono_cloud (φ : PlanarNorm) (n : ℕ)
    {A B : Set Plane} (hAB : A ⊆ B) (hB : B.Finite) (x : Plane) :
    rescaledHeight φ n A x ≤ rescaledHeight φ n B x := by
  unfold rescaledHeight heightReal
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact_mod_cast ENat.toNat_le_toNat (sharpnessP1_height_mono_cloud φ hAB x) (height_ne_top hB x)

/-- Both walls have eventual normalized height at least a fixed positive
multiple of their width, with probability one. -/
theorem sharpnessP1_two_wall_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : ℝ) (D : ℚ), 2 < R → 8 * (R + 1) < (D : ℝ) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n)
        (poissonIntensity (sharpnessOrderHull (sharpnessSource R D)) fun _ => (n : ℝ))) →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        c * ((D : ℝ) / 4) ≤ rescaledHeight Lemma23Counterexample.ellOne n
          (X n ω ∩ sharpnessWallPlus D) (pt (-(5 * (D : ℝ) / 2)) (5 * (D : ℝ) / 2)) ∧
        c * ((D : ℝ) / 4) ≤ rescaledHeight Lemma23Counterexample.ellOne n
          (X n ω ∩ sharpnessWallMinus D) (pt (5 * (D : ℝ) / 2) (-(5 * (D : ℝ) / 2))) := by
  obtain ⟨c, hc, hgrowth⟩ := sharpnessP1_restricted_box_growth
  refine ⟨c, hc, ?_⟩
  intro R D hR hD Ω _ P _ X hX
  have hDr : (0 : ℝ) < D := by linarith
  have hDq : (0 : ℚ) < D := by exact_mod_cast hDr
  have hp := sharpnessP1_wallOpenPlus_properties (R := R) hDr
  have hm := sharpnessP1_wallOpenMinus_properties (R := R) hDr
  have hs := sharpnessSource_isBounded hR hD
  have hpb : Bornology.IsBounded (sharpnessP1_wallOpenPlus D) := hs.subset (fun x hx => by
    simp only [sharpnessSource, mem_union]
    exact Or.inl (Or.inl (Or.inr (hp.2.1 hx))))
  have hmb : Bornology.IsBounded (sharpnessP1_wallOpenMinus D) := hs.subset (fun x hx => by
    simp only [sharpnessSource, mem_union]
    exact Or.inl (Or.inr (hm.2.1 hx)))
  have hplus := hgrowth _ _ (sharpnessOrderHull_isOpen _).measurableSet hp.1 hpb hp.2.2 Ω P X hX
  have hminus := hgrowth _ _ (sharpnessOrderHull_isOpen _).measurableSet hm.1 hmb hm.2.2 Ω P X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    have hadm : IsAdmissibleDensity (sharpnessOrderHull (sharpnessSource R D)) (fun _ => 1) := by
      refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
    have hbound := sharpnessOrderHull_isBounded _ hs
    refine ae_all_iff.2 fun n => ?_
    have hh := (hX n).ae_finite_inter MeasurableSet.univ
      (by simpa only [mul_one] using hadm.poissonIntensity_lt_top hbound n univ)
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
