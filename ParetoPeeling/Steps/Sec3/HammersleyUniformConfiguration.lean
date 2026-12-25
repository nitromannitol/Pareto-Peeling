import ParetoPeeling.Steps.Sec3.HammersleyMoveInsertion

/-! # Uniform Poisson configuration support

Uniform Poisson particles remain in their sampling interval, have constant
mean intensity there, and integrate against the normalized interval law.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace ParetoPeeling

/-- Scaling a uniform interval expectation recovers the Lebesgue integral. -/
theorem integral_realIntervalLaw_scale (L rate : ℝ) (hL : 0 < L) (f : ℝ → ℝ) :
    (rate * L) * (∫ x, f x ∂(realIntervalLaw L)) =
      rate * ∫ x in Ioc 0 L, f x := by
  rw [realIntervalLaw, ProbabilityTheory.cond, integral_smul_measure,
    Real.volume_Ioc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hL.le)]
  simp only [sub_zero, smul_eq_mul]
  field_simp

end ParetoPeeling

namespace ParetoPeeling

/-- The uniform interval law is concentrated on its defining interval. -/
theorem realIntervalLaw_ae_mem (L : ℝ) : ∀ᵐ x ∂(realIntervalLaw L), x ∈ Ioc 0 L := by
  have hz : realIntervalLaw L (Ioc 0 L)ᶜ = 0 := by
    rw [realIntervalLaw, cond_apply measurableSet_Ioc, Set.inter_compl_self, measure_empty, mul_zero]
  filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hz] with x hx
  simpa only [mem_compl_iff, not_not] using hx

/-- Samples of an interval-supported law stay in that interval. -/
theorem poissonConfigurationLaw_ae_mem_interval (L : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Ioc 0 L) (r : ℝ≥0) :
    ∀ᵐ A ∂(poissonConfigurationLaw r ν), ∀ x ∈ A.points, x ∈ Ioc 0 L := by
  classical
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  let P := (poissonMeasure r).prod Q
  have hQ : ∀ᵐ Y ∂Q, ∀ i : ℕ, Y i ∈ Ioc 0 L := by
    apply ae_all_iff.2
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.tendsto_ae hν
  have hP : ∀ᵐ p ∂P, ∀ i : ℕ, p.2 i ∈ Ioc 0 L :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae hQ
  have hm : MeasurableSet {A : FinitePointConfiguration ℝ | ∀ x ∈ A.points, x ∈ Ioc 0 L} := by
    have h := (FinitePointConfiguration.measurableSet_exists_mem (B := (Ioc 0 L)ᶜ)
      measurableSet_Ioc.compl).compl
    convert h using 1
    ext A
    simp
  apply (ae_map_iff FinitePointConfiguration.measurable_sample.aemeasurable hm).2
  filter_upwards [hP] with p hp
  intro x hx
  change x ∈ (if Pairwise (fun i j => p.2 i ≠ p.2 j) then sampleFinset p.2 p.1 else ∅) at hx
  split_ifs at hx with hpair
  · unfold sampleFinset at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  · simp at hx


/-- The expected number of uniform Poisson particles in a subinterval. -/
theorem poisson_uniformConfiguration_integral_count (L rate t : ℝ) (hL : 0 < L) (hrate : 0 ≤ rate)
    (ht0 : 0 ≤ t) (htL : t ≤ L) :
    let ν := realIntervalLaw L
    let r : ℝ≥0 := ⟨rate * L, mul_nonneg hrate hL.le⟩
    (∫ A : FinitePointConfiguration ℝ, (A.count (Ioc 0 t) : ℝ)
      ∂(poissonConfigurationLaw r ν)) = rate * t := by
  dsimp only
  letI : IsProbabilityMeasure (realIntervalLaw L) := realIntervalLaw_isProbabilityMeasure hL
  rw [poissonConfigurationLaw_integral_count _ _ (realIntervalLaw_singleton L) measurableSet_Ioc,
    realIntervalLaw_real_Ioc hL le_rfl ht0 htL]
  change (rate * L) * ((t - 0) / L) = rate * t
  simp only [sub_zero]
  field_simp

end ParetoPeeling
