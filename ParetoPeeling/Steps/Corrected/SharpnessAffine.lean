import ParetoPeeling.Steps.Corrected.SharpnessSquare
import ParetoPeeling.Proofs.Sec2.AffineInvariance

/-! # Transport in area-preserving sharpness coordinates -/

open Set MeasureTheory

namespace ParetoPeeling

/-- Peeling heights in the normalized frame are the original heights at
the corresponding points of the transported cloud. -/
theorem sharpness_height_comp_frame (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane)
    (A : Set Plane) (hA : A.Finite) (x : Plane) :
    height (φ.compLinearEquiv M) A x = height φ (M '' A) (M x) := by
  have h := cor23 φ (M '' A) (hA.image M) M.symm (M x)
  simpa only [LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply,
    Set.image_image, Function.comp_def, Set.image_id'] using h.symm

/-- The same coordinate change transports rescaled heights. -/
theorem sharpness_rescaledHeight_comp_frame (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane)
    (A : Set Plane) (hA : A.Finite) (n : ℕ) (x : Plane) :
    rescaledHeight (φ.compLinearEquiv M) n A x = rescaledHeight φ n (M '' A) (M x) := by
  simp only [rescaledHeight, heightReal, sharpness_height_comp_frame φ M A hA x]

/-- The image of the normalized square is open, bounded, convex, and Pareto
efficient for the original norm. -/
theorem sharpness_image_square_geometry (φ : PlanarNorm) (M : Plane ≃ₗ[ℝ] Plane) :
    IsOpen (M '' Prop43Refutation.domain) ∧ Bornology.IsBounded (M '' Prop43Refutation.domain) ∧
      Convex ℝ (M '' Prop43Refutation.domain) ∧
      IsParetoEfficient φ (M '' Prop43Refutation.domain) := by
  let T : Plane ≃L[ℝ] Plane := M.toContinuousLinearEquiv
  have ho : IsOpen (M '' Prop43Refutation.domain) :=
    T.isOpenMap _ Prop43Refutation.isOpen_domain
  have hb : Bornology.IsBounded (M '' Prop43Refutation.domain) :=
    T.lipschitz.isBounded_image Prop43Refutation.isBounded_domain
  have hc : Convex ℝ (M '' Prop43Refutation.domain) :=
    Prop43Refutation.convex_domain.linear_image M.toLinearMap
  exact ⟨ho, hb, hc, lemma41 thm21 φ _ ho hb hc⟩

/-- A determinant-one frame preserves planar Lebesgue measure. -/
theorem sharpness_map_volume (M : Plane ≃ₗ[ℝ] Plane)
    (hdet : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1) :
    Measure.map M volume = (volume : Measure Plane) := by
  have hne : LinearMap.det (M : Plane →ₗ[ℝ] Plane) ≠ 0 := by rw [hdet]; norm_num
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane) hne
  rw [LinearEquiv.coe_coe] at h
  simpa only [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] using h

/-- Under a determinant-one frame, the Poisson intensity is transported by
composition of its density with the inverse frame. -/
theorem sharpness_poissonIntensity_map (M : Plane ≃ₗ[ℝ] Plane)
    (hdet : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1)
    {U : Set Plane} (hU : IsOpen U) (f : Plane → ℝ) (n : ℕ) :
    (poissonIntensity U fun x => (n : ℝ) * f x).map M =
      poissonIntensity (M '' U) fun z => (n : ℝ) * f (M.symm z) := by
  let S : Plane ≃ₜ Plane := M.toContinuousLinearEquiv.toHomeomorph
  have hv : Measure.map S volume = ENNReal.ofReal 1 • (volume : Measure Plane) := by
    simpa only [S, ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquiv', ENNReal.ofReal_one, one_smul] using
      sharpness_map_volume M hdet
  have h := DualOne.poissonIntensity_map_homeomorph S (c := 1) (by norm_num) hv hU f n
  simpa only [S, ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearEquiv.coe_symm_toHomeomorph,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_toContinuousLinearEquiv_symm',
    one_mul] using h

/-- The image of each Poisson cloud has the transported intensity. -/
theorem sharpness_poisson_image (M : Plane ≃ₗ[ℝ] Plane)
    (hdet : LinearMap.det (M : Plane →ₗ[ℝ] Plane) = 1)
    {U : Set Plane} (hU : IsOpen U) (f : Plane → ℝ) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Set Plane)
    (hX : IsPoissonPointProcess P X (poissonIntensity U fun x => (n : ℝ) * f x)) :
    IsPoissonPointProcess P (fun ω => M '' X ω)
      (poissonIntensity (M '' U) fun z => (n : ℝ) * f (M.symm z)) := by
  rw [← sharpness_poissonIntensity_map M hdet hU f n]
  exact hX.image M.toContinuousLinearEquiv.continuous.measurable M.injective

end ParetoPeeling
