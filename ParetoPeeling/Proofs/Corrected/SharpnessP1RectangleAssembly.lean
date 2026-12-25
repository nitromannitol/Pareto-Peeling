import ParetoPeeling.Steps.Corrected.SharpnessP1WallIdentity
import ParetoPeeling.Steps.Corrected.SharpnessP1WideDomain
import ParetoPeeling.Steps.Corrected.SharpnessP1Uniform
import ParetoPeeling.Steps.Corrected.SharpnessP1Transport

/-! # Assembly of the constant-density sharpness theorem -/

open Set Filter MeasureTheory

namespace ParetoPeeling

universe u

/-- The two uniform rectangle-chain limits imply Theorem L, using the
almost-sure local height identity supplied by the wall construction. -/
theorem sharpnessP1_L_of_rectangle_limits (hI : LongestChainBoxInput)
    (hrect : ∀ (R : ℝ) (D : ℚ), 2 < R → 8 * (R + 1) < (D : ℝ) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → Set Plane),
      (∀ n, IsPoissonPointProcess P (X n)
        (poissonIntensity (sharpnessOrderHull (sharpnessSource R D)) fun _ => (n : ℝ))) →
      ∀ᵐ ω ∂P, ∀ K : Set Plane, IsCompact K →
        K ⊆ Metric.ball (0 : Plane) (1 / 4 : ℝ) →
        TendstoUniformlyOn (fun (n : ℕ) x => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((longestChain (X n ω ∩ {z : Plane | -R < z 0 ∧ z 0 < x 0 ∧
            -1 < z 1 ∧ z 1 < x 1})).toNat : ℝ))
          (fun x => 2 * Real.sqrt ((R + x 0) * (1 + x 1))) atTop K ∧
        TendstoUniformlyOn (fun (n : ℕ) x => (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((longestChain (X n ω ∩ {z : Plane | x 0 < z 0 ∧ z 0 < 1 ∧
            x 1 < z 1 ∧ z 1 < R})).toNat : ℝ))
          (fun x => 2 * Real.sqrt ((1 - x 0) * (R - x 1))) atTop K) :
    Thm11SharpnessLStmt.{u} := by
  obtain ⟨c, hc, hid⟩ := sharpnessP1_ae_local_identity hI
  intro φ hφ
  obtain ⟨p, M, R, D, hp, hdet, hR, hD, hwide, ⟨a, b, ha, hb, hM0, hM1⟩,
    ho, hbdd, hconn, hnconv, heff, hcompat, hball, hnot, htest⟩ :=
      sharpnessP1_domain_with_wide_rational_walls φ hφ c hc
  refine ⟨M '' sharpnessOrderHull (sharpnessSource R D), M, R, hR, hdet,
    ho, hbdd, hconn, hnconv, heff, hcompat, hball, hnot, htest, ?_⟩
  intro Ω _ P _ X hX
  obtain ⟨p', hp', hf, hq⟩ := sharpness_normalForm_of_scaled_axes φ M hp ha hb hM0 hM1
  have hflat : interior ((φ.compLinearEquiv M).flatCone p') =
      {z : Plane | 0 < z 0 ∧ 0 < z 1} := by
    rw [hf]; exact interior_nonnegQuadrant
  have hfacet : interior ((φ.compLinearEquiv M).facetCone p') =
      {z : Plane | z 0 < 0 ∧ 0 < z 1} := by
    rw [hq, sharpness_interior_upperLeftQuadrant]
  let U := sharpnessOrderHull (sharpnessSource R D)
  have hUb : Bornology.IsBounded U :=
    sharpnessOrderHull_isBounded _ (sharpnessSource_isBounded hR hD)
  apply sharpnessP1_transport_poisson_limit φ M hdet (sharpnessOrderHull_isOpen _) hUb
    (sharpnessLocalProfile R) P X hX
  intro Y hY
  have hfin : ∀ᵐ ω ∂P, ∀ n, (Y n ω).Finite := by
    have hdens : IsAdmissibleDensity U (fun _ => 1) := by
      refine ⟨⟨1, ?_⟩, ?_, continuousOn_const⟩ <;> simp
    refine ae_all_iff.2 fun n => ?_
    exact ((hY n).ae_finite_inter MeasurableSet.univ
      (by simpa only [mul_one] using hdens.poissonIntensity_lt_top hUb n univ)).mono
      fun ω hω => by simpa only [inter_univ] using hω
  filter_upwards [hfin, hid (φ.compLinearEquiv M) p' R D hp' hflat hfacet hR hD hwide
    Ω P Y hY, hrect R D hR hD Ω P Y hY] with ω hfin hidentity hlimits
  intro K hK hKb
  apply sharpnessP1_uniform_profile_of_chain_limits _ R _ K (Eventually.of_forall hfin) ?_
    (hlimits K hK hKb).1 (hlimits K hK hKb).2
  filter_upwards [hidentity] with n hn
  intro x hx
  have hxnorm : ‖x‖ < (1 / 4 : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hKb hx
  have hx0 : |x 0| < (1 / 3 : ℝ) := (abs_coord_le_norm x 0).trans_lt (by linarith)
  have hx1 : |x 1| < (1 / 3 : ℝ) := (abs_coord_le_norm x 1).trans_lt (by linarith)
  exact hn x hx0 hx1

end ParetoPeeling
