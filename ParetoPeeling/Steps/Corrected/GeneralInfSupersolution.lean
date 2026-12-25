import ParetoPeeling.Steps.Corrected.GeneralInfConvolution

/-! # Viscosity contacts for quadratic inf-convolution -/

open Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace ParetoPeeling

/-- A translated test with an additive constant is smooth at the translated
point, with the same gradient. -/
theorem smoothTest_translate (ψ : Plane → ℝ) (x q : Plane) (c : ℝ)
    (hψ : IsSmoothTestFunctionAt ψ x) :
    IsSmoothTestFunctionAt (fun z => ψ (z + q) - c) (x - q) ∧
      gradient (fun z => ψ (z + q) - c) (x - q) = gradient ψ x := by
  have he : x - q + q = x := by abel
  constructor
  · obtain ⟨V, hV, hψV⟩ := hψ
    let T : Plane → Plane := fun z => z + q
    have hT : Continuous T := continuous_id.add continuous_const
    refine ⟨T ⁻¹' V, hT.continuousAt.preimage_mem_nhds (by simpa [T, he] using hV), ?_⟩
    have ht : ContDiffOn ℝ ∞ T (T ⁻¹' V) := (contDiff_id.add contDiff_const).contDiffOn
    exact (hψV.comp ht (fun _ hz => hz)).sub contDiffOn_const
  · simp only [gradient, fderiv_sub_const, fderiv_comp_add_right, he]

/-- A lower test for an inf-convolution satisfies the supersolution inequality
at any minimizing point inside the domain. -/
theorem generalInfConvolution_lowerTest_supersolution {φ : PlanarNorm}
    {U : Set Plane} {f b ψ : Plane → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ x, 0 ≤ b x) (hsuper : IsViscositySupersolution φ.effHamiltonian f U b)
    {x q : Plane} (hq : generalInfConvolution b ε x = b (x - q) + ‖q‖ ^ 2 / (2 * ε))
    (hU : x - q ∈ U) (hψ : IsSmoothTestFunctionAt ψ x)
    (ht : TouchesFromBelow ψ (generalInfConvolution b ε) x) :
    f (x - q) ≤ φ.effHamiltonian (gradient ψ x) := by
  have hs := smoothTest_translate ψ x q (‖q‖ ^ 2 / (2 * ε)) hψ
  have ht' := generalInfConvolution_touchesFromBelow hb hε hq ht
  have h := hsuper.2 (x - q) hU _ hs.1 ht'
  rwa [hs.2] at h

/-- Away from the boundary, a lower test yields the original supersolution
inequality at a point within the uniform minimizing radius. -/
theorem generalInfConvolution_lowerTest_nearby {φ : PlanarNorm}
    {U : Set Plane} {f b ψ : Plane → ℝ} {ε B r : ℝ} (hε : 0 < ε)
    (hb : ∀ x, 0 ≤ b x) (hB : ∀ x, b x ≤ B) (hlsc : LowerSemicontinuous b)
    (hsuper : IsViscositySupersolution φ.effHamiltonian f U b)
    {x : Plane} (hr : Real.sqrt (2 * ε * B) ≤ r)
    (hball : Metric.closedBall x r ⊆ U) (hψ : IsSmoothTestFunctionAt ψ x)
    (ht : TouchesFromBelow ψ (generalInfConvolution b ε) x) :
    ∃ y ∈ U, dist y x ≤ Real.sqrt (2 * ε * B) ∧
      f y ≤ φ.effHamiltonian (gradient ψ x) := by
  have hB0 : 0 ≤ B := (hb x).trans (hB x)
  have hroot : 0 ≤ 2 * ε * B := by positivity
  obtain ⟨q, hq⟩ := generalInfConvolution_exists_minimizer hb hlsc hε x
  have hsq := generalInfConvolution_minimizer_sq_le hb hε hq
  have hsq' : ‖q‖ ^ 2 ≤ 2 * ε * B := hsq.trans (by nlinarith [hB x])
  have hqnorm : ‖q‖ ≤ Real.sqrt (2 * ε * B) := by
    nlinarith [Real.sq_sqrt hroot, norm_nonneg q, Real.sqrt_nonneg (2 * ε * B)]
  have hdist : dist (x - q) x = ‖q‖ := by simp
  have hU : x - q ∈ U := hball (by rw [Metric.mem_closedBall, hdist]; exact hqnorm.trans hr)
  exact ⟨x - q, hU, by rw [hdist]; exact hqnorm,
    generalInfConvolution_lowerTest_supersolution hε hb hsuper hq hU hψ ht⟩

end ParetoPeeling
