import ParetoPeeling.Proofs.Corrected.SharpnessP1KEquivalence
import ParetoPeeling.Steps.Corrected.SharpnessP1StrictFrame
import ParetoPeeling.Steps.Corrected.SharpnessP1AlmostSureContact
import ParetoPeeling.Steps.Corrected.SharpnessP1LargeSquare
import ParetoPeeling.Steps.Corrected.SharpnessP1OpenCoreSmallError

/-! # Smooth-density sharpness theorem -/

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ContDiff Topology

namespace ParetoPeeling

universe u

/-- Theorem K: the one-pair classification and a smooth-density
counterexample on a compatible parallelogram for two facet pairs. -/
theorem thm11SharpnessK (hI : LongestChainBoxInput) : Thm11SharpnessKStmt.{u} := by
  intro φ hφ
  refine ⟨sharpnessP1_K_equivalence.{u} hI φ hφ, ?_⟩
  intro htwo
  obtain ⟨c, hc, hae⟩ := sharpnessP1_ae_counterexample_contact.{u} hI
  obtain ⟨p, M, R, hp, hdet, hR, ⟨a, b, ha, hb, hM0, hM1⟩, hstrict⟩ :=
    sharpnessP1_strict_frame_of_two_pairs φ htwo
  obtain ⟨p', hp', hf, hq⟩ := sharpness_normalForm_of_scaled_axes φ M hp ha hb hM0 hM1
  have hflat : interior ((φ.compLinearEquiv M).flatCone p') =
      {z : Plane | 0 < z 0 ∧ 0 < z 1} := by rw [hf]; exact interior_nonnegQuadrant
  have hfacet : interior ((φ.compLinearEquiv M).facetCone p') =
      {z : Plane | z 0 < 0 ∧ 0 < z 1} := by rw [hq, sharpness_interior_upperLeftQuadrant]
  obtain ⟨D, hDlarge⟩ := exists_rat_gt
    (max (8 * (R + 1)) ((2 * (R + 1) + 1) * 4 / c))
  have hD : 8 * (R + 1) < (D : ℝ) := lt_of_le_of_lt (le_max_left _ _) hDlarge
  have hDpos : 0 < (D : ℝ) := by linarith
  have hwide : 2 * (R + 1) + 1 < c * ((D : ℝ) / 4) := by
    have h := lt_of_le_of_lt (le_max_right (8 * (R + 1)) _) hDlarge
    have h' := (div_lt_iff₀ hc).mp h
    nlinarith
  let B : ℝ := 3 * D + R + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have hBR : R < B := by dsimp [B]; linarith
  have hBD : 3 * (D : ℝ) < B := by dsimp [B]; linarith
  let V := sharpnessP1_square B
  obtain ⟨hcore, hpU, hmU, hbox⟩ := sharpnessP1_square_contains_sources hR hDpos hBR hBD
  have hV : IsOpen V := sharpnessP1_square_isOpen B hB.le
  have hVb : Bornology.IsBounded V := sharpnessP1_square_bounded B hB.le
  have hVc : Convex ℝ V := sharpnessP1_square_convex B
  have hBall : ball (0 : Plane) (1 / 4 : ℝ) ⊆ V := by
    intro x hx
    have hn : ‖x‖ < (1 / 4 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx
    constructor <;> (apply lt_trans ((abs_coord_le_norm x _).trans_lt hn); linarith)
  have hH : Continuous φ.effHamiltonian := (prop26 φ).2
  obtain ⟨E, hE, hcontact⟩ := sharpnessP1_counterexample_contact φ M R hR hH hstrict
  obtain ⟨ε, η, δ, hε, hε1, hη, hη1, hδ, herr⟩ :=
    sharpnessP1_exists_small_open_core_error R B E hE
  let f : Plane → ℝ := fun x => sharpnessP1_smoothDensity ε η R D (M.symm x)
  let U := M '' V
  have hU : IsOpen U := M.toContinuousLinearEquiv.isOpenMap _ hV
  have hUb : Bornology.IsBounded U := M.toContinuousLinearEquiv.lipschitz.isBounded_image hVb
  have hUc : Convex ℝ U := hVc.linear_image M.toLinearMap
  have heff : IsParetoEfficient φ U := lemma41 thm21 φ _ hU hUb hUc
  have hcompat : IsCompatible φ U := by
    dsimp [U, V]
    rw [sharpnessP1_square_eq_orderHull B hB.le]
    exact sharpnessP1_image_orderHull_compatible φ M p hp ha hb hM0 hM1 _
  have hfsmooth : ContDiff ℝ ∞ f :=
    (sharpnessP1_smoothDensity_contDiff ε η R D).comp M.symm.toContinuousLinearEquiv.contDiff
  refine ⟨U, f, ⟨M, B, hB, rfl⟩, hU, hUb, hUc, heff, hcompat, hfsmooth,
    ⟨η, 1, hη, fun x => sharpnessP1_smoothDensity_bounds hη1 (M.symm x)⟩, ?_⟩
  intro Ω _ P _ X hX
  have hcontact' : ∀ A : ℕ → Set Plane, (∀ n, (A n).Finite) →
      (∀ y ∈ ball (0 : Plane) (1 / 4 : ℝ),
        (sharpnessLocalProfile R y : EReal) ≤ lowerHalfRelaxedLimit
          (fun n => rescaledHeight (φ.compLinearEquiv M) n (M.symm '' A n)) y ∧
        upperHalfRelaxedLimit (fun n => rescaledHeight (φ.compLinearEquiv M) n
          (M.symm '' A n)) y ≤ ((sharpnessLocalProfile R y + E : ℝ) : EReal)) →
      ∃ x ∈ M '' ball (0 : Plane) (1 / 4 : ℝ), ∃ ψ : Plane → ℝ,
        (∃ W ∈ 𝓝 x, ∀ y ∈ W, f y = f x) ∧ IsSmoothTestFunctionAt ψ x ∧
        TouchesFromAboveEReal ψ (upperHalfRelaxedLimit
          (fun n => rescaledHeight φ n (A n))) x ∧ f x < φ.effHamiltonian (gradient ψ x) := by
    intro A hfin hbound
    exact hcontact A ε η D E hfin hε le_rfl hbound
  have h := hae φ M p' V ε η R D B δ hdet hp' hflat hfacet hV hVb hcore hpU hmU hbox
    hε hε1 hη hη1 hR hD hB hδ hwide hH hstrict E hE hcontact' herr.le Ω P X hX
  filter_upwards [h] with sample hsample
  obtain ⟨x, hx, ψ, hlocal, hsmooth, htouch, hineq⟩ := hsample
  exact ⟨x, Set.image_mono hBall hx, ψ, hlocal, hsmooth, htouch, hineq⟩

end ParetoPeeling
