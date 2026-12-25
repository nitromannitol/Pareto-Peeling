import ParetoPeeling.Steps.Sec3.HammersleyEventConfiguration

/-! # Hammersley event location intensity

Collapsing the sink strip to a single mark produces Lebesgue update intensity
and a point mass with the sink rate.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ParetoPeeling

/-- Encode a sink location by `-1` and leave a positive update location unchanged. -/
noncomputable def hammersleyEventLocation (x : ℝ) : ℝ := if x ≤ 0 then -1 else x

/-- The event-location encoding is measurable. -/
theorem measurable_hammersleyEventLocation : Measurable hammersleyEventLocation := by
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_id

/-- The image of spatial Lebesgue measure on the update-and-sink strip is
Lebesgue measure on the update interval plus the sink atom. -/
theorem hammersleyEventLocation_map (L rate : ℝ) (hL : 0 ≤ L) (hrate : 0 < rate) :
    ((volume : Measure ℝ).restrict (Ioc (-(1 / rate)) L)).map hammersleyEventLocation =
      (volume : Measure ℝ).restrict (Ioc 0 L) +
        ENNReal.ofReal (1 / rate) • Measure.dirac (-1) := by
  have hneg : -(1 / rate) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hrate.le)
  have hsplit : Ioc (-(1 / rate)) L = Ioc (-(1 / rate)) 0 ∪ Ioc 0 L :=
    (Ioc_union_Ioc_eq_Ioc hneg hL).symm
  have hdisj : Disjoint (Ioc (-(1 / rate)) 0) (Ioc 0 L) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [hsplit, Measure.restrict_union hdisj measurableSet_Ioc,
    Measure.map_add _ _ measurable_hammersleyEventLocation]
  have hsink : ((volume : Measure ℝ).restrict (Ioc (-(1 / rate)) 0)).map hammersleyEventLocation =
      ENNReal.ofReal (1 / rate) • Measure.dirac (-1) := by
    rw [Measure.map_congr (show hammersleyEventLocation =ᵐ[(volume : Measure ℝ).restrict (Ioc (-(1 / rate)) 0)]
      (fun _ => (-1 : ℝ)) from ?_), Measure.map_const]
    · rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      simp
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (-(1 / rate)) 0)
        measurableSet_Ioc] with x hx
      simp [hammersleyEventLocation, hx.2]
  have hupdate : ((volume : Measure ℝ).restrict (Ioc 0 L)).map hammersleyEventLocation =
      (volume : Measure ℝ).restrict (Ioc 0 L) := by
    rw [Measure.map_congr (show hammersleyEventLocation =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 L)]
      id from ?_), Measure.map_id]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 L)
      measurableSet_Ioc] with x hx
    simp [hammersleyEventLocation, not_le.mpr hx.1]
  rw [hsink, hupdate, add_comm]

/-- Convert an update/sink flag and sampled location to the event location. -/
noncomputable def hammersleySampleLocation (q : Bool × ℝ) : ℝ := if q.1 then q.2 else -1

/-- The sampled event-location map is measurable. -/
theorem measurable_hammersleySampleLocation : Measurable hammersleySampleLocation := by
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd measurable_const

/-- The sampled event location is a mixture of the update law and the sink atom. -/
theorem hammersleySampleLocation_map (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : unitInterval) :
    ((bernoulliMeasure true false p).prod ν).map hammersleySampleLocation =
      unitInterval.toNNReal p • ν +
        unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac (-1) := by
  rw [bernoulliMeasure_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ measurable_hammersleySampleLocation, Measure.map_smul, Measure.map_smul,
    Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map measurable_hammersleySampleLocation measurable_prodMk_left,
    Measure.map_map measurable_hammersleySampleLocation measurable_prodMk_left]
  have ht : hammersleySampleLocation ∘ Prod.mk true = id := by funext x; rfl
  have hf : hammersleySampleLocation ∘ Prod.mk false = fun _ => (-1 : ℝ) := by funext x; rfl
  rw [ht, hf, Measure.map_id, Measure.map_const, measure_univ, one_smul]

end ParetoPeeling
