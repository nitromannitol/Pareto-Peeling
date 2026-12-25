import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothRestrictedGap
import ParetoPeeling.Steps.Corrected.SharpnessP1SmoothCoreLimits
import ParetoPeeling.Steps.Corrected.SharpnessP1OpenCoreUpper
import ParetoPeeling.Steps.Corrected.SharpnessP1HeightSandwich
import ParetoPeeling.Steps.Corrected.SharpnessP1RelaxedSandwich

/-! # Local half-relaxed profile bounds for the smooth cloud -/

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology

namespace ParetoPeeling

universe u

/-- The upper and lower half-relaxed limits are trapped by the local
sharpness profile and the explicit transition and background error. -/
theorem sharpnessP1_smooth_ae_profile_bounds (hI : LongestChainBoxInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ψ : PlanarNorm) (p : Plane) (U : Set Plane)
      (ε η R : ℝ) (D : ℚ) (B δ : ℝ),
      p ∈ ψ.cornerSet →
      interior (ψ.flatCone p) = {z : Plane | 0 < z 0 ∧ 0 < z 1} →
      interior (ψ.facetCone p) = {z : Plane | z 0 < 0 ∧ 0 < z 1} →
      IsOpen U → Bornology.IsBounded U → sharpnessCore R ⊆ U →
      sharpnessP1_wallOpenPlus D ⊆ U → sharpnessP1_wallOpenMinus D ⊆ U →
      U ⊆ rect (pt (-B) (-B)) (pt B B) →
      0 < ε → ε < 1 → 0 < η → η ≤ 1 → 2 < R →
      8 * (R + 1) < (D : ℝ) → 0 < B → 0 < δ →
      2 * (R + 1) + 1 < c * ((D : ℝ) / 4) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n)
        (poissonIntensity U fun x => (n : ℝ) * sharpnessP1_smoothDensity ε η R D x)) →
      ∀ᵐ ω ∂P, ∀ x ∈ Metric.ball (0 : Plane) (1 / 4 : ℝ),
        (sharpnessLocalProfile R x : EReal) ≤
          lowerHalfRelaxedLimit (fun n => rescaledHeight ψ n (X n ω)) x ∧
        upperHalfRelaxedLimit (fun n => rescaledHeight ψ n (X n ω)) x ≤
          ((sharpnessLocalProfile R x + 2 * Real.sqrt (η * ((2*B) * (2*B))) +
            8 * Real.sqrt (ε * (R+1+ε)) + 5*δ : ℝ) : EReal) := by
  obtain ⟨c, hc, hlower⟩ := sharpnessP1_smooth_ae_restricted_lower.{u} hI
  refine ⟨c, hc, ?_⟩
  intro ψ p U ε η R D B δ hp hflat hfacet hU hUb hcore hpU hmU hbox hε hε1 hη hη1 hR hD hB hδ hwide Ω _ P _ X hX
  have hDr : (2 : ℝ) < D := by linarith
  have hlo := hlower ψ p U ε η R D hp hflat hfacet hU hUb hcore hpU hmU hε hη hη1 hR hD hwide Ω P X hX
  have hup := sharpnessP1_smooth_open_core_chain_upper hI U hU.measurableSet hUb ε η R D B
    hε hε1 hη hη1 hR hDr hB hbox Ω P X hX δ hδ
  have hlim := sharpnessP1_smooth_uniform_core_limits hI U hUb ε η R D hε hη hη1 hR hcore Ω P X hX
  have hfin : ∀ᵐ ω ∂P, ∀ n, (X n ω).Finite := by
    refine ae_all_iff.2 fun n => ?_
    have h := (hX n).ae_finite_inter MeasurableSet.univ
      ((sharpnessP1_smoothDensity_admissible U hη hη1).poissonIntensity_lt_top hUb n univ)
    simpa only [inter_univ] using h
  filter_upwards [hlo, hup, hlim, hfin] with ω hlo hup hlim hfin
  intro x hx
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (isOpen_ball.mem_nhds hx)
  let V := Metric.closedBall x (r / 2)
  have hVn : V ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (half_pos hr)
  have hVc : IsCompact V := isCompact_closedBall _ _
  have hVsub : V ⊆ Metric.ball (0 : Plane) (1 / 4 : ℝ) :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrsub
  obtain ⟨hlim1, hlim2⟩ := hlim V hVc hVsub
  let F : ℕ → Plane → ℝ := fun n q => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    ((longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < q 0 ∧ -1 < z 1 ∧ z 1 < q 1})).toNat : ℝ)
  let G : ℕ → Plane → ℝ := fun n q => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    ((longestChain (X n ω ∩ {z : Plane | q 0 < z 0 ∧ z 0 < 1 ∧ q 1 < z 1 ∧ z 1 < R})).toNat : ℝ)
  let v : ℕ → Plane → ℝ := fun n q => min (F n q) (G n q)
  have hv : TendstoUniformlyOn v (sharpnessLocalProfile R) atTop V := by
    have h := sharpnessP1_tendstoUniformlyOn_min hlim1 hlim2
    convert h using 1
    funext q
    simp only [sharpnessLocalProfile, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), min_comm]
  have hg : ContinuousAt (sharpnessLocalProfile R) x := by
    unfold sharpnessLocalProfile
    fun_prop
  have hcmp : ∀ᶠ n : ℕ in atTop, ∀ y ∈ V,
      v n y ≤ rescaledHeight ψ n (X n ω) y ∧
      rescaledHeight ψ n (X n ω) y ≤ v n y +
        (2 * Real.sqrt (η * ((2*B) * (2*B))) + 8 * Real.sqrt (ε * (R+1+ε)) + 5*δ) := by
    filter_upwards [hlo, hup] with n hlo hup
    intro y hy
    have hyball := hVsub hy
    have hynorm : ‖y‖ < (1 / 4 : ℝ) := by simpa only [Metric.mem_ball, dist_zero_right] using hyball
    have hy0 : |y 0| < 1 / 3 := lt_trans ((abs_coord_le_norm y 0).trans_lt hynorm) (by norm_num)
    have hy1 : |y 1| < 1 / 3 := lt_trans ((abs_coord_le_norm y 1).trans_lt hynorm) (by norm_num)
    have h := sharpnessP1_rescaledHeight_chain_sandwich ψ p hp hflat (hfin n)
      inter_subset_left inter_subset_left y n (hlo y hy0 hy1)
    have hu := hup y (by linarith) (by linarith)
    dsimp only [v, F, G] at h ⊢
    constructor
    · exact h.1
    · apply h.2.trans
      rw [← min_add_add_right]
      apply min_le_min
      · simpa only [Prop43Refutation.openLL] using hu.1
      · simpa only [Prop43Refutation.openUR] using hu.2
  have h := sharpnessP1_halfRelaxed_sandwich hVn hv hg hcmp
  constructor
  · exact h.1
  · convert h.2 using 1; ring_nf

end ParetoPeeling
