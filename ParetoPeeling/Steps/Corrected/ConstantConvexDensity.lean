import ParetoPeeling.Proofs.Sec6.ConditionalSupersolution

/-! # Exact density bound in flat-cone coordinates -/

open MeasureTheory Filter Set
open scoped ENNReal Pointwise

namespace ParetoPeeling

/-- For a constant density on `U`, its image density in flat-cone coordinates
is bounded everywhere by the density times the basis Jacobian. The explicit
indicator representative is needed for pointwise simplex suprema. -/
theorem exists_flatCone_const_image_density {φ : PlanarNorm} {p : Plane}
    (hp : p ∈ φ.cornerSet) {U : Set Plane} {f : Plane → ℝ}
    (hU : IsOpen U) (hf : IsAdmissibleDensity U f) {c : ℝ} (hcpos : 0 < c)
    (hconst : ∀ x ∈ U, f x = c) :
    ∃ g : Plane → ℝ, (∀ z, 0 ≤ g z) ∧
      (∀ z, g z ≤ cross (φ.flatW p) (φ.flatV p) * c) ∧
      (∀ K : Set Plane, IsCompact K → MemLp g ⊤ (volume.restrict K)) ∧
      ∀ n : ℕ, (poissonIntensity U fun x => (n : ℝ) * f x).map
          (qLinearMap (φ.flatW p) (φ.flatV p)) =
        poissonIntensity Set.univ fun z => (n : ℝ) * g z := by
  have hJ := ConeReduction.cross_flatW_flatV_pos hp
  set w := φ.flatW p
  set v := φ.flatV p
  have hc : cross w v ≠ 0 := hJ.ne'
  set e := qLinearEquiv hc with he
  set L := qLinearMap w v
  have hL : ⇑e.symm = L := coe_qLinearEquiv_symm hc
  let em : Plane ≃ᵐ Plane := e.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hem : ⇑em = L := rfl
  have hLm : Measurable L := measurable_qLinearMap hc
  have hdet : LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane) ≠ 0 := e.symm.isUnit_det'.ne_zero
  have hdete : LinearMap.det (e : Plane →ₗ[ℝ] Plane) = cross w v := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, he, qLinearEquiv_apply, cross]
    ring
  set J := |(LinearMap.det (e.symm : Plane →ₗ[ℝ] Plane))⁻¹| with hJdef
  have hJval : J = cross w v := by
    rw [hJdef, LinearEquiv.det_coe_symm, inv_inv, hdete, abs_of_pos hJ]
  have hvol : Measure.map L volume = ENNReal.ofReal J • (volume : Measure Plane) := by
    rw [← hL]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hLU : L '' U = e ⁻¹' U := by rw [← hL]; exact e.image_symm_eq_preimage U
  have he_cont : Continuous e := e.toContinuousLinearEquiv.continuous
  have hLUm : MeasurableSet (L '' U) := (hLU ▸ hU.preimage he_cont).measurableSet
  have hmemLU : ∀ z, z ∈ L '' U → e z ∈ U := fun z hz => by rw [hLU] at hz; exact hz
  set g : Plane → ℝ := fun z => J * (L '' U).indicator (fun z => f (e z)) z with hgdef
  have hind0 : ∀ z, 0 ≤ (L '' U).indicator (fun z => f (e z)) z := fun z =>
    indicator_nonneg (fun z hz => (hf.2.1 _ (hmemLU z hz)).le) z
  have hindle : ∀ z, (L '' U).indicator (fun z => f (e z)) z ≤ c := fun z => by
    by_cases hz : z ∈ L '' U
    · rw [indicator_of_mem hz, hconst _ (hmemLU z hz)]
    · rw [indicator_of_notMem hz]; exact hcpos.le
  refine ⟨g, fun z => mul_nonneg (abs_nonneg _) (hind0 z), ?_, fun K _ => ?_, fun n => ?_⟩
  · intro z
    rw [← hJval]
    exact mul_le_mul_of_nonneg_left (hindle z) (abs_nonneg _)
  · have hmeas : AEMeasurable ((L '' U).indicator (fun z => f (e z))) (volume.restrict K) :=
      (aemeasurable_indicator_iff hLUm).2
        ((hf.2.2.comp he_cont.continuousOn fun z hz => hmemLU z hz).aemeasurable hLUm)
    refine memLp_top_of_bound ((hmeas.const_mul J).aestronglyMeasurable) (J * c)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hind0 z))]
    exact mul_le_mul_of_nonneg_left (hindle z) (abs_nonneg _)
  · ext S hS
    rw [Measure.map_apply hLm hS, poissonIntensity_apply _ _ (hLm hS), poissonIntensity_apply _ _ hS, inter_univ,
      inter_comm, ← setLIntegral_indicator hU.measurableSet]
    set F : Plane → ℝ≥0∞ := (L '' U).indicator (fun z => ENNReal.ofReal ((n : ℝ) * f (e z))) with hF
    have hcomp : ∀ x, U.indicator (fun x => ENNReal.ofReal ((n : ℝ) * f x)) x = F (L x) := fun x => by
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, hF, indicator_of_mem (mem_image_of_mem L hx), ← hL, e.apply_symm_apply]
      · rw [indicator_of_notMem hx, hF,
          indicator_of_notMem fun h => hx ((injective_qLinearMap hc).mem_set_image.1 h)]
    have hRHS : ∀ z, ENNReal.ofReal ((n : ℝ) * g z) = ENNReal.ofReal J * F z := fun z => by
      by_cases hz : z ∈ L '' U
      · simp only [hgdef, hF, indicator_of_mem hz]
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 1
        ring
      · simp [hgdef, hF, indicator_of_notMem hz]
    simp_rw [hcomp, hRHS]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : ∫⁻ z in S, F z ∂(Measure.map L volume) = ∫⁻ x in L ⁻¹' S, F (L x) := by
      rw [← hem, MeasurableEquiv.restrict_map, lintegral_map_equiv]
    rw [← h1, hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

end ParetoPeeling
