import ParetoPeeling.Statements.Thm11Sharpness
import ParetoPeeling.Infra.NormGeometry
import ParetoPeeling.Proofs.Sec4.Comparison
import ParetoPeeling.Steps.Sec7.Prop71

/-! # The upper contact of the constant-density local profile

This proves the deterministic arithmetic behind the local profile: the average
of the two branch tangents touches their minimum from above at the origin.
-/

open Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace ParetoPeeling

/-- The weighted arithmetic-geometric mean inequality used for the two branches. -/
lemma sharpness_two_sqrt_le_weighted_sum {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    2 * Real.sqrt (a * b) ≤ t * a + b / t := by
  have hu : 0 ≤ t * a := mul_nonneg ht.le ha
  have hv : 0 ≤ b / t := div_nonneg hb ht.le
  have hp : t * a * (b / t) = a * b := by field_simp
  have hs : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have hq := sq_nonneg (t * a - b / t)
  have hn := Real.sqrt_nonneg (a * b)
  nlinarith

/-- The affine upper contact of the two square-root branches. -/
noncomputable def sharpnessProfileTest (R : ℝ) (z : Plane) : ℝ :=
  2 * Real.sqrt R + ((Real.sqrt R - (Real.sqrt R)⁻¹) / 2) * (-z 0 + z 1)

/-- The profile lies below its averaged tangent on the square where both branches
have nonnegative factors. -/
theorem sharpness_profile_le_test {R : ℝ} (hR : 0 < R) {z : Plane}
    (hz0a : 0 ≤ 1 - z 0) (hz0b : 0 ≤ R + z 0)
    (hz1a : 0 ≤ R - z 1) (hz1b : 0 ≤ 1 + z 1) :
    sharpnessLocalProfile R z ≤ sharpnessProfileTest R z := by
  have hr : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hr2 : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR.le
  have h1 := sharpness_two_sqrt_le_weighted_sum hz0a hz1a hr
  have h2 := sharpness_two_sqrt_le_weighted_sum hz1b hz0b hr
  have hmin1 : min (Real.sqrt ((1 - z 0) * (R - z 1)))
      (Real.sqrt ((R + z 0) * (1 + z 1))) ≤ Real.sqrt ((1 - z 0) * (R - z 1)) := min_le_left _ _
  have hmin2 : min (Real.sqrt ((1 - z 0) * (R - z 1)))
      (Real.sqrt ((R + z 0) * (1 + z 1))) ≤ Real.sqrt ((1 + z 1) * (R + z 0)) := by
    simpa only [mul_comm] using (min_le_right (Real.sqrt ((1 - z 0) * (R - z 1)))
      (Real.sqrt ((R + z 0) * (1 + z 1))))
  have hinv : Real.sqrt R * (Real.sqrt R)⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  unfold sharpnessLocalProfile sharpnessProfileTest
  rw [div_eq_mul_inv] at h1 h2
  nlinarith

/-- At the origin both branches and their averaged tangent agree. -/
theorem sharpness_profile_test_zero {R : ℝ} :
    sharpnessLocalProfile R 0 = sharpnessProfileTest R 0 := by
  simp [sharpnessLocalProfile, sharpnessProfileTest]

/-- The affine test touches the local profile from above at the origin. -/
theorem sharpness_profile_test_touches {R : ℝ} (hR : 2 < R) :
    TouchesFromAbove (sharpnessProfileTest R) (sharpnessLocalProfile R) 0 := by
  refine ⟨1 / 2, by norm_num, ?_, sharpness_profile_test_zero.symm⟩
  intro z hz
  have hn : ‖z‖ ≤ (1 / 2 : ℝ) := by simpa using hz
  have h0 : |z 0| ≤ (1 / 2 : ℝ) := by
    have hc : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    exact hc.trans hn
  have h1 : |z 1| ≤ (1 / 2 : ℝ) := by
    have hc : |z 1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1
    exact hc.trans hn
  have h0' := abs_le.1 h0
  have h1' := abs_le.1 h1
  exact sharpness_profile_le_test (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

/-- The affine contact is a smooth test function. -/
theorem sharpness_profile_test_smooth (R : ℝ) : IsSmoothTestFunctionAt (sharpnessProfileTest R) 0 := by
  refine ⟨univ, univ_mem, ?_⟩
  have c0 : ContDiff ℝ ∞ fun z : Plane => z 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have c1 : ContDiff ℝ ∞ fun z : Plane => z 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact (contDiff_const.add (contDiff_const.mul (c0.neg.add c1))).contDiffOn

/-- The gradient of the upper contact is `d(-1,1)`, with `d` the slope of the profile. -/
theorem sharpness_profile_test_gradient (R : ℝ) (x : Plane) :
    gradient (sharpnessProfileTest R) x =
      ((Real.sqrt R - (Real.sqrt R)⁻¹) / 2) • pt (-1) 1 := by
  let d : ℝ := (Real.sqrt R - (Real.sqrt R)⁻¹) / 2
  have d0 : HasFDerivAt (fun y : Plane => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have d1 : HasFDerivAt (fun y : Plane => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hd : HasFDerivAt (sharpnessProfileTest R) _ x :=
    ((d0.neg.add d1).const_mul d).const_add (2 * Real.sqrt R)
  have hproj (i : Fin 2) (y : Plane) :
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i y = y i := rfl
  have hg : HasGradientAt (sharpnessProfileTest R) (d • pt (-1) 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hd.congr_fderiv ?_
    ext y
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, hproj,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, starRingEnd_apply,
      star_trivial, inner_eq_coord, pt_zero, pt_one]
    ring
  exact hg.gradient

/-- The upper contact persists under any invertible linear change of coordinates. -/
theorem sharpness_profile_test_touches_comp {R : ℝ} (hR : 2 < R)
    (M : Plane ≃ₗ[ℝ] Plane) :
    TouchesFromAbove (fun x => sharpnessProfileTest R (M.symm x))
      (fun x => sharpnessLocalProfile R (M.symm x)) 0 := by
  obtain ⟨r, hr, hle, heq⟩ := sharpness_profile_test_touches hR
  let L : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap (M.symm : Plane →ₗ[ℝ] Plane)
  have hn : {x : Plane | L x ∈ Metric.closedBall 0 r} ∈ 𝓝 0 := by
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by
      simpa using (L.continuous.continuousAt : ContinuousAt L 0).tendsto
    have h := ht (Metric.closedBall_mem_nhds (0 : Plane) hr)
    exact h
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ / 2, by linarith, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ Metric.ball (0 : Plane) δ := by
      apply Metric.mem_ball.mpr
      have := Metric.mem_closedBall.mp hy
      linarith
    exact hle (M.symm y) (hδsub hy')
  · simpa using heq

/-- The transported affine contact is a smooth test function. -/
theorem sharpness_profile_test_smooth_comp (R : ℝ) (M : Plane ≃ₗ[ℝ] Plane) :
    IsSmoothTestFunctionAt (fun x => sharpnessProfileTest R (M.symm x)) 0 := by
  let L : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap (M.symm : Plane →ₗ[ℝ] Plane)
  have c0 : ContDiff ℝ ∞ fun z : Plane => (M.symm z) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp L.contDiff
  have c1 : ContDiff ℝ ∞ fun z : Plane => (M.symm z) 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp L.contDiff
  refine ⟨univ, univ_mem, ?_⟩
  exact (contDiff_const.add (contDiff_const.mul (c0.neg.add c1))).contDiffOn

/-- The covector `(-1,1)` transported from the adapted coordinates. -/
noncomputable def sharpnessTransportedDirection (M : Plane ≃ₗ[ℝ] Plane) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm
    (((InnerProductSpace.toDual ℝ Plane) (pt (-1) 1)).comp
      (LinearMap.toContinuousLinearMap (M.symm : Plane →ₗ[ℝ] Plane)))

/-- Pairing with the transported direction is the difference of the two
adapted coordinates. -/
theorem sharpness_transportedDirection_inner (M : Plane ≃ₗ[ℝ] Plane) (y : Plane) :
    ⟪sharpnessTransportedDirection M, y⟫_ℝ = -(M.symm y) 0 + (M.symm y) 1 := by
  change ⟪(InnerProductSpace.toDual ℝ Plane).symm
    (((InnerProductSpace.toDual ℝ Plane) (pt (-1) 1)).comp
      (LinearMap.toContinuousLinearMap (M.symm : Plane →ₗ[ℝ] Plane))), y⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_eq_coord, pt_zero, pt_one]
  change (-1 : ℝ) * (M.symm y) 0 + 1 * (M.symm y) 1 = _
  ring

/-- The gradient of the transported test is the transported covector scaled by
the slope of the profile. -/
theorem sharpness_profile_test_gradient_comp (R : ℝ) (M : Plane ≃ₗ[ℝ] Plane) :
    gradient (fun x => sharpnessProfileTest R (M.symm x)) 0 =
      ((Real.sqrt R - (Real.sqrt R)⁻¹) / 2) • sharpnessTransportedDirection M := by
  let d : ℝ := (Real.sqrt R - (Real.sqrt R)⁻¹) / 2
  let L : Plane →L[ℝ] Plane := LinearMap.toContinuousLinearMap (M.symm : Plane →ₗ[ℝ] Plane)
  have d0 : HasFDerivAt (fun y : Plane => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have d1 : HasFDerivAt (fun y : Plane => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hd : HasFDerivAt (sharpnessProfileTest R) _ 0 :=
    ((d0.neg.add d1).const_mul d).const_add (2 * Real.sqrt R)
  have hd' : HasFDerivAt (sharpnessProfileTest R)
      (d • (-EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) (L 0) := by simpa using hd
  have hcomp := hd'.comp 0 L.hasFDerivAt
  have hg : HasGradientAt (fun x => sharpnessProfileTest R (M.symm x))
      (d • sharpnessTransportedDirection M) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext y
    simp only [ContinuousLinearMap.comp_apply, add_apply, neg_apply, smul_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      starRingEnd_apply, star_trivial]
    have hq : ⟪sharpnessTransportedDirection M, y⟫_ℝ = ⟪pt (-1) 1, L y⟫_ℝ := by
      exact InnerProductSpace.toDual_symm_apply
    rw [hq, inner_eq_coord, pt_zero, pt_one]
    change d * (-(L y) 0 + (L y) 1) = _
    ring
  exact hg.gradient

/-- A sufficiently elongated rectangle makes the slope of the upper contact
strictly supercritical for any positive Hamiltonian value. -/
theorem sharpness_exists_supercritical_radius {h : ℝ} (hh : 0 < h) :
    ∃ R : ℝ, 2 < R ∧
      0 < (Real.sqrt R - (Real.sqrt R)⁻¹) / 2 ∧
      1 < ((Real.sqrt R - (Real.sqrt R)⁻¹) / 2) ^ 2 * h := by
  let s := Real.sqrt h
  have hs : 0 < s := Real.sqrt_pos.mpr hh
  have hs2 : s ^ 2 = h := Real.sq_sqrt hh.le
  let t : ℝ := 2 + 2 * s⁻¹
  have ht : 2 < t := by
    have := inv_pos.mpr hs
    dsimp [t]
    linarith
  have ht0 : 0 ≤ t := by linarith
  have hinv : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let d : ℝ := (t - t⁻¹) / 2
  have hd : s⁻¹ < d := by dsimp [d, t] at *; linarith
  have hd0 : 0 < d := (inv_pos.mpr hs).trans hd
  have hds : 1 < d * s := by
    have hmul := mul_lt_mul_of_pos_right hd hs
    simpa [inv_mul_cancel₀ hs.ne'] using hmul
  have hsq : 1 < (d * s) ^ 2 := by nlinarith
  have hprod : (d * s) ^ 2 = d ^ 2 * h := by rw [mul_pow, hs2]
  refine ⟨t ^ 2, by nlinarith, ?_, ?_⟩
  · simpa only [Real.sqrt_sq ht0] using hd0
  · rw [Real.sqrt_sq ht0]
    change 1 < d ^ 2 * h
    rw [← hprod]
    exact hsq

/-- Positive Hamiltonian in the transported direction produces a strict
upper contact for some choice of the profile parameter. -/
theorem sharpness_exists_strict_profile_contact (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) (hpos : 0 < φ.effHamiltonian (sharpnessTransportedDirection M)) :
    ∃ R : ℝ, 2 < R ∧
      1 < φ.effHamiltonian (gradient (fun x => sharpnessProfileTest R (M.symm x)) 0) := by
  obtain ⟨R, hR, hd, hstrict⟩ := sharpness_exists_supercritical_radius hpos
  refine ⟨R, hR, ?_⟩
  rw [sharpness_profile_test_gradient_comp, φ.effHamiltonian_smul hd]
  exact hstrict

/-- One corner whose generators have positive pairing product suffices to
produce the strict upper contact in the transported coordinates. -/
theorem sharpness_exists_strict_profile_contact_of_corner (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) {p : Plane} (hp : p ∈ φ.cornerSet)
    (hpair : 0 < ⟪sharpnessTransportedDirection M, φ.flatV p⟫_ℝ *
      ⟪sharpnessTransportedDirection M, φ.flatW p⟫_ℝ) :
    ∃ R : ℝ, 2 < R ∧
      1 < φ.effHamiltonian (gradient (fun x => sharpnessProfileTest R (M.symm x)) 0) :=
  sharpness_exists_strict_profile_contact φ M (PlanarNorm.effHamiltonian_pos_of_mem_cornerSet hp hpair)

/-- If both generators of a corner lie strictly above the diagonal in adapted
coordinates, that corner supplies the positive Hamiltonian term. -/
theorem sharpness_corner_pairing_of_above_diagonal (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) (p : Plane)
    (hv : (M.symm (φ.flatV p)) 0 < (M.symm (φ.flatV p)) 1)
    (hw : (M.symm (φ.flatW p)) 0 < (M.symm (φ.flatW p)) 1) :
    0 < ⟪sharpnessTransportedDirection M, φ.flatV p⟫_ℝ *
      ⟪sharpnessTransportedDirection M, φ.flatW p⟫_ℝ := by
  rw [sharpness_transportedDirection_inner, sharpness_transportedDirection_inner]
  exact mul_pos (by linarith) (by linarith)

/-- A strict Hamiltonian inequality at the transported upper contact rules out
the viscosity subsolution property on any set containing the origin. -/
theorem sharpness_profile_not_subsolution_comp (φ : PlanarNorm) {R : ℝ} (hR : 2 < R)
    (M : Plane ≃ₗ[ℝ] Plane) {U : Set Plane} (h0 : (0 : Plane) ∈ U)
    (hstrict : 1 < φ.effHamiltonian
      (gradient (fun x => sharpnessProfileTest R (M.symm x)) 0)) :
    ¬ IsViscositySubsolution φ.effHamiltonian (fun _ => 1) U
      (fun x => sharpnessLocalProfile R (M.symm x)) := by
  intro hsub
  exact (not_lt_of_ge (hsub.2 0 h0 _ (sharpness_profile_test_smooth_comp R M)
    (sharpness_profile_test_touches_comp hR M))) hstrict

/-- A positive corner pairing produces the strict contact and failure of the
viscosity subsolution condition for one common profile parameter. -/
theorem sharpness_profile_obstruction_of_corner (φ : PlanarNorm)
    (M : Plane ≃ₗ[ℝ] Plane) {p : Plane} (hp : p ∈ φ.cornerSet)
    (hpair : 0 < ⟪sharpnessTransportedDirection M, φ.flatV p⟫_ℝ *
      ⟪sharpnessTransportedDirection M, φ.flatW p⟫_ℝ)
    {U : Set Plane} (h0 : (0 : Plane) ∈ U) :
    ∃ R : ℝ, 2 < R ∧
      ¬ IsViscositySubsolution φ.effHamiltonian (fun _ => 1) U
        (fun x => sharpnessLocalProfile R (M.symm x)) ∧
      ∃ ψ : Plane → ℝ, IsSmoothTestFunctionAt ψ 0 ∧
        TouchesFromAbove ψ (fun x => sharpnessLocalProfile R (M.symm x)) 0 ∧
        1 < φ.effHamiltonian (gradient ψ 0) := by
  obtain ⟨R, hR, hstrict⟩ := sharpness_exists_strict_profile_contact_of_corner φ M hp hpair
  exact ⟨R, hR, sharpness_profile_not_subsolution_comp φ hR M h0 hstrict,
    fun x => sharpnessProfileTest R (M.symm x), sharpness_profile_test_smooth_comp R M,
    sharpness_profile_test_touches_comp hR M, hstrict⟩

end ParetoPeeling
