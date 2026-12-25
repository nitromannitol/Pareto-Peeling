import ParetoPeeling.Steps.Sec3.HammersleyMarkedIntensity

/-! # Restricting the marked cloud away from the sink

On a measurable region that excludes the sink line, the marked intensity is
the update probability times the unmarked time-location product law.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- The planar time-location map is measurable. -/
theorem measurable_planarPoint : Measurable (fun q : ℝ × ℝ => pt q.1 q.2) := by
  have h : Measurable (fun q : ℝ × ℝ => (q.1, (true, q.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact measurable_hammersleyMarkedPoint.comp h

/-- Away from the sink line, restriction removes the sink contribution from
the marked intensity. -/
theorem hammersleyMarkedPoint_restrict (τ ν : Measure ℝ)
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ν] (p : unitInterval)
    {S : Set Plane} (hS : MeasurableSet S) (hsink : ∀ t : ℝ, pt t (-1) ∉ S) :
    (((τ.prod ((bernoulliMeasure true false p).prod ν)).map hammersleyMarkedPoint).restrict S) =
      (unitInterval.toNNReal p : ℝ≥0∞) • (((τ.prod ν).map (fun q => pt q.1 q.2)).restrict S) := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
    Measure.map_apply measurable_hammersleyMarkedPoint (hB.inter hS),
    Measure.map_apply measurable_planarPoint (hB.inter hS),
    Measure.prod_apply (measurable_hammersleyMarkedPoint (hB.inter hS)),
    Measure.prod_apply (measurable_planarPoint (hB.inter hS))]
  have hsection (t : ℝ) :
      Prod.mk t ⁻¹' hammersleyMarkedPoint ⁻¹' (B ∩ S) =
        {true} ×ˢ ((fun x : ℝ => pt t x) ⁻¹' (B ∩ S)) := by
    ext q
    rcases q with ⟨b, x⟩
    cases b
    · simp only [mem_preimage, hammersleyMarkedPoint, Bool.false_eq_true, ↓reduceIte,
        mem_inter_iff, mem_prod, mem_singleton_iff, false_and, iff_false]
      exact fun h => hsink t h.2
    · simp [hammersleyMarkedPoint]
  have hp : bernoulliMeasure true false p {true} = unitInterval.toNNReal p :=
    bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)
  simp_rw [hsection, Measure.prod_prod, hp]
  rw [lintegral_const_mul' _ _ (by simp)]
  congr 1

end ParetoPeeling
