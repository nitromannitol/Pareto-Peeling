import ParetoPeeling.Steps.Corrected.SharpnessP1WallInterior
import ParetoPeeling.Steps.Corrected.SharpnessP1WallGap

/-! # Almost-sure local identity from sufficiently distant walls -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParetoPeeling

/-- Sufficiently wide rational walls provide the local height identity almost
surely for every query in the coordinate square. -/
theorem sharpnessP1_ae_local_identity (hI : LongestChainBoxInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ψ : PlanarNorm) (p : Plane) (R : ℝ) (D : ℚ),
      p ∈ ψ.cornerSet →
      interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1} →
      interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1} →
      2 < R → 8 * (R + 1) < (D : ℝ) → 2 * (R + 1) + 1 < c * ((D : ℝ) / 4) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n)
        (poissonIntensity (sharpnessOrderHull (sharpnessSource R D)) fun _ => (n : ℝ))) →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x : Plane, |x 0| < 1 / 3 → |x 1| < 1 / 3 →
        height ψ (X n ω) x = min
          (longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧ -1 < z 1 ∧ z 1 < x 1}))
          (longestChain (X n ω ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧ x 1 < z 1 ∧ z 1 < R})) := by
  obtain ⟨c, hc, hwalls⟩ := sharpnessP1_two_wall_growth
  refine ⟨c, hc, ?_⟩
  intro ψ p R D hp hflat hfacet hR hD hwide Ω _ P _ X hX
  let U := sharpnessOrderHull (sharpnessSource R D)
  have hU : IsOpen U := sharpnessOrderHull_isOpen _
  have hUb : Bornology.IsBounded U := sharpnessOrderHull_isBounded _ (sharpnessSource_isBounded hR hD)
  have hf : IsAdmissibleDensity U (fun _ => 1) := by
    refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have hh := (hX n).ae_finite_inter MeasurableSet.univ
      (by simpa only [mul_one] using hf.poissonIntensity_lt_top hUb n univ)
    simpa only [inter_univ] using hh
  have hsub : ∀ᵐ ω ∂P, ∀ n, X n ω ⊆ U := by
    refine ae_all_iff.2 fun n => ?_
    exact ((hX n).ae_inter_eq_empty_of_measure_eq_zero hU.measurableSet.compl (by
      rw [poissonIntensity_apply _ _ hU.measurableSet.compl, compl_inter_self]; simp)).mono
      fun ω hω => by rwa [← sdiff_eq, sdiff_eq_empty] at hω
  let f : Plane → ℝ := U.indicator (fun _ => 1)
  have hY : ∀ n, IsPoissonPointProcess P (X n) (poissonIntensity univ fun x => (n : ℝ) * f x) := by
    intro n
    rw [← sharpnessP1_poissonIntensity_indicator U hU.measurableSet]
    exact hX n
  have hnt : ∀ᵐ ω ∂P, ∀ n, ∀ x ∈ X n ω, ∀ y ∈ X n ω,
      (x 0 = y 0 ∨ x 1 = y 1) → x = y := by
    refine ae_all_iff.2 fun n => ?_
    refine prop31NoTiesStep_holds Ω P _ _ (hY n) fun K _ => ⟨n, fun B hB _ => ?_⟩
    rw [poissonIntensity_apply _ _ hB, inter_univ, ← setLIntegral_const]
    apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    have hfle : f z ≤ 1 := by
      by_cases hz : z ∈ U <;> simp [f, hz]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hcore := sharpnessP1_core_chain_scaled_upper hI U hU.measurableSet R hR Ω P X hX 1 one_pos
  have hwall := hwalls R D hR hD Ω P X hX
  filter_upwards [hfin, hsub, hnt, hcore, hwall] with ω hfin hsub hnt hcore hwall
  filter_upwards [hcore, hwall, eventually_ge_atTop 1] with n hcore hwall hn
  have hnpos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (zero_lt_one.trans_le hn)) _
  have hplus : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ sharpnessCore R)).toNat : ℝ) <
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * heightReal Lemma23Counterexample.ellOne
        (X n ω ∩ sharpnessWallPlus D) (pt (-(5 * (D : ℝ) / 2)) (5 * (D : ℝ) / 2)) := by
    exact hcore.trans_lt (hwide.trans_le hwall.1)
  have hminus : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((longestChain (X n ω ∩ sharpnessCore R)).toNat : ℝ) <
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * heightReal Lemma23Counterexample.ellOne
        (X n ω ∩ sharpnessWallMinus D) (pt (5 * (D : ℝ) / 2) (-(5 * (D : ℝ) / 2))) := by
    exact hcore.trans_lt (hwide.trans_le hwall.2)
  exact sharpnessP1_local_identity_of_scaled_wall_gap ψ p hp hflat hfacet hR hD
    (hfin n) (hsub n) (hnt n) _ _ hnpos hplus hminus

end ParetoPeeling
