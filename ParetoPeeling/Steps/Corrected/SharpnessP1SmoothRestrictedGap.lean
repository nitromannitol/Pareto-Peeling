import ParetoPeeling.Steps.Corrected.SharpnessP1RestrictedLower
import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothWallGrowth
import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothCore
import ParetoPeeling.Steps.Corrected.SharpnessP1DensityUpper

/-! # The smooth cloud has a wall gap on the restricted order hull -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling

universe u

/-- Wide walls give a local height lower bound for the full smooth cloud. -/
theorem sharpnessP1_smooth_ae_restricted_lower (hI : LongestChainBoxInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ψ : PlanarNorm) (p : Plane) (U : Set Plane)
      (ε η R : ℝ) (D : ℚ),
      p ∈ ψ.cornerSet →
      interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1} →
      interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1} →
      IsOpen U → Bornology.IsBounded U → sharpnessCore R ⊆ U →
      sharpnessP1_wallOpenPlus D ⊆ U → sharpnessP1_wallOpenMinus D ⊆ U →
      0 < ε → 0 < η → η ≤ 1 → 2 < R → 8 * (R + 1) < (D : ℝ) →
      2 * (R + 1) + 1 < c * ((D : ℝ) / 4) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n)
        (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x)) →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x : Plane, |x 0| < 1 / 3 → |x 1| < 1 / 3 →
        min (longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1}))
          (longestChain (X n ω ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R})) ≤
        height ψ (X n ω) x := by
  obtain ⟨c, hc, hwalls⟩ := sharpnessP1_smooth_two_wall_growth.{u}
  refine ⟨c, hc, ?_⟩
  intro ψ p U ε η R D hp hflat hfacet hU hUb hcore hpU hmU hε hη hη1 hR hD hwide Ω _ P _ X hX
  let H := sharpnessOrderHull (sharpnessSource R D)
  have hH : IsOpen H := sharpnessOrderHull_isOpen _
  have hDr : (0 : ℝ) < D := by linarith
  have hpH := (sharpnessP1_wallOpenPlus_properties (R := R) hDr).2.2
  have hmH := (sharpnessP1_wallOpenMinus_properties (R := R) hDr).2.2
  let Y : ℕ → Ω → Set Plane := fun n ω => X n ω ∩ (U ∩ H)
  have hY : ∀ n, IsPoissonPointProcess P (Y n)
      (poissonIntensity (U ∩ H) fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x) :=
    fun n => sharpnessP1_poisson_restrict_domain (hX n) (hU.inter hH).measurableSet inter_subset_left
  have hwall := hwalls (U ∩ H) ε η R D hε hη hη1 hR hD (hUb.subset inter_subset_left)
    (fun x hx => ⟨hpU hx, hpH hx⟩) (fun x hx => ⟨hmU hx, hmH hx⟩) Ω P Y hY
  have hcorebd := sharpnessP1_smooth_core_chain_scaled_upper hI U ε η R D hε hR hcore Ω P X hX 1 one_pos
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have hh := (hX n).ae_finite_inter MeasurableSet.univ
      ((sharpnessP1_smoothDensity_admissible U hη hη1).poissonIntensity_lt_top hUb n univ)
    simpa only [inter_univ] using hh
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := by
    refine ae_all_iff.2 fun n => ?_
    exact ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← Set.sdiff_eq, sdiff_eq_empty] at hω
  let f : Plane → ℝ := U.indicator (sharpnessP1_smoothDensity ε η R D)
  have hX' : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity univ fun x => (n : ℝ) * f x) := by
    intro n
    rw [← sharpnessP1_poissonIntensity_indicator_density U hU.measurableSet]
    exact hX n
  have hnt : ∀ᵐ ω ∂P, ∀ n, ∀ x ∈ X n ω, ∀ y ∈ X n ω,
      (x 0 = y 0 ∨ x 1 = y 1) → x = y := by
    refine ae_all_iff.2 fun n => ?_
    refine prop31NoTiesStep_holds Ω P _ _ (hX' n) fun K _ => ⟨n, fun B hB _ => ?_⟩
    rw [poissonIntensity_apply _ _ hB, inter_univ, ← setLIntegral_const]
    apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    have hfle : f z ≤ 1 := by
      by_cases hz : z ∈ U
      · simpa [f, hz] using (sharpnessP1_smoothDensity_bounds hη1 z).2
      · simp [f, hz]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  filter_upwards [hfin, hsub, hnt, hcorebd, hwall] with ω hfin hsub hnt hcorebd hwall
  filter_upwards [hcorebd, hwall, eventually_ge_atTop 1] with n hcorebd hwall hn
  have hYeq : Y n ω = X n ω ∩ H := by
    ext z
    simp only [Y, mem_inter_iff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub n h.1, h.2⟩⟩
  rw [hYeq] at hwall
  have hchain : ((longestChain ((X n ω ∩ H) ∩ sharpnessCore R)).toNat : ℝ) ≤
      ((longestChain (X n ω ∩ sharpnessCore R)).toNat : ℝ) := by
    apply Nat.cast_le.mpr
    apply ENat.toNat_le_toNat _
    · have hle : longestChain (X n ω ∩ sharpnessCore R) ≤ (X n ω ∩ sharpnessCore R).encard :=
        iSup_le fun _ => iSup_le fun hA => iSup_le fun _ => Set.encard_le_encard hA
      exact (hle.trans_lt ((hfin n).subset inter_subset_left).encard_lt_top).ne
    · apply longestChain_mono
      exact inter_subset_inter_left _ inter_subset_left
  have hcorebd' := (mul_le_mul_of_nonneg_left hchain (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hcorebd
  have hnpos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (zero_lt_one.trans_le hn)) _
  apply sharpnessP1_full_height_lower_of_restricted_gap ψ p hp hflat hfacet hR hD (hfin n) (hnt n) _ _ hnpos
  · exact hcorebd'.trans_lt (hwide.trans_le hwall.1)
  · exact hcorebd'.trans_lt (hwide.trans_le hwall.2)

end ParetoPeeling
