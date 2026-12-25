import ParetoPeeling.Steps.Sec3.FinitePlanarEnumeration
import ParetoPeeling.Steps.Sec3.HammersleyChronologicalEvents

/-! # Chronological evolution of finite event configurations

Enumerate a finite planar event configuration, sort it by time, and apply
its update and sink events to a particle configuration.
-/

open Set MeasureTheory ProbabilityTheory Filter
namespace ParetoPeeling

/-- Decode the spatial mark into update/sink data. -/
noncomputable def hammersleyEventData (z : Plane) : Bool × ℝ :=
  (decide (z 1 ≠ -1), z 1)

/-- Decoding an event mark is measurable. -/
theorem measurable_hammersleyEventData : Measurable hammersleyEventData := by
  have hcoord : Measurable (fun z : Plane => z 1) :=
    (measurable_pi_apply 1).comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable
  have hb : Measurable (fun z : Plane => decide (z 1 ≠ -1)) := by
    have hs : MeasurableSet {z : Plane | z 1 ≠ -1} :=
      (measurableSet_eq_fun hcoord measurable_const).compl
    simpa using (Measurable.ite hs measurable_const measurable_const :
      Measurable (fun z : Plane => if z 1 ≠ -1 then true else false))
  exact hb.prodMk hcoord

/-- The time coordinates of a measurable enumeration of the event cloud. -/
noncomputable def hammersleyConfigurationTimes (E : FinitePointConfiguration Plane) (i : ℕ) : ℝ :=
  (E.planarPointAt i) 0

/-- The decoded event data of the measurable enumeration. -/
noncomputable def hammersleyConfigurationData (E : FinitePointConfiguration Plane) (i : ℕ) : Bool × ℝ :=
  hammersleyEventData (E.planarPointAt i)

/-- The enumerated time sequence is measurable. -/
theorem measurable_hammersleyConfigurationTimes : Measurable hammersleyConfigurationTimes := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply 0).comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable).comp
    (FinitePointConfiguration.measurable_planarPointAt i)

/-- The enumerated event-data sequence is measurable. -/
theorem measurable_hammersleyConfigurationData : Measurable hammersleyConfigurationData := by
  apply measurable_pi_lambda
  intro i
  exact measurable_hammersleyEventData.comp (FinitePointConfiguration.measurable_planarPointAt i)

/-- Sort the enumerated data by their time coordinates. -/
noncomputable def hammersleyConfigurationSortedData (E : FinitePointConfiguration Plane) (i : ℕ) : Bool × ℝ :=
  hammersleyConfigurationData E (chronologicalSampleOrder E.points.card (hammersleyConfigurationTimes E) i)

/-- The number of events in a finite configuration is measurable. -/
theorem FinitePointConfiguration.measurable_card_plane :
    Measurable (fun E : FinitePointConfiguration Plane => E.points.card) := by
  simpa [FinitePointConfiguration.count] using
    (FinitePointConfiguration.measurable_count (α := Plane) MeasurableSet.univ)

/-- A single chronological index depends measurably on the count and times. -/
theorem measurable_chronologicalSampleOrder_pair (i : ℕ) :
    Measurable (fun p : ℕ × (ℕ → ℝ) => chronologicalSampleOrder p.1 p.2 i) := by
  apply measurable_from_prod_countable_right
  intro n
  exact measurable_chronologicalSampleOrder n i

/-- The index of an event in chronological order is measurable. -/
theorem measurable_hammersleyConfigurationSortedIndex (i : ℕ) :
    Measurable (fun E : FinitePointConfiguration Plane =>
      chronologicalSampleOrder E.points.card (hammersleyConfigurationTimes E) i) :=
by
  change Measurable ((fun p : ℕ × (ℕ → ℝ) => chronologicalSampleOrder p.1 p.2 i) ∘
    (fun E : FinitePointConfiguration Plane => (E.points.card, hammersleyConfigurationTimes E)))
  exact (measurable_chronologicalSampleOrder_pair i).comp
    (FinitePointConfiguration.measurable_card_plane.prodMk measurable_hammersleyConfigurationTimes)

/-- The chronological event-data sequence is measurable. -/
theorem measurable_hammersleyConfigurationSortedData : Measurable hammersleyConfigurationSortedData := by
  apply measurable_pi_lambda
  intro i
  have hpair : Measurable (fun E : FinitePointConfiguration Plane =>
      (hammersleyConfigurationData E,
        chronologicalSampleOrder E.points.card (hammersleyConfigurationTimes E) i)) :=
    measurable_hammersleyConfigurationData.prodMk (measurable_hammersleyConfigurationSortedIndex i)
  exact measurable_sequence_eval.comp hpair

/-- Evolve the initial particles through all events in chronological order. -/
noncomputable def hammersleyConfigurationChronologicalEvolve
    (A : FinitePointConfiguration ℝ) (E : FinitePointConfiguration Plane) : FinitePointConfiguration ℝ :=
  hammersleyEventPrefix A (hammersleyConfigurationSortedData E) E.points.card

/-- Chronological evolution is jointly measurable in the initial particles
and event configuration. -/
theorem measurable_hammersleyConfigurationChronologicalEvolve :
    Measurable (fun p : FinitePointConfiguration ℝ × FinitePointConfiguration Plane =>
      hammersleyConfigurationChronologicalEvolve p.1 p.2) := by
  exact measurable_hammersleyEventPrefix_random.comp
    ((FinitePointConfiguration.measurable_card_plane.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_hammersleyConfigurationSortedData.comp measurable_snd)))

end ParetoPeeling
