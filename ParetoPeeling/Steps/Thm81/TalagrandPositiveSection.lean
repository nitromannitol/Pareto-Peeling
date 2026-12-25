import Mathlib.MeasureTheory.Measure.Prod

/-! # Positive sections of measurable product sets

A measurable product set loses no measure when points with null sections
are removed. This supports compact approximation of product events.
-/

open MeasureTheory Set

namespace ParetoPeeling.HigherDim

/-- The part of a measurable product set whose vertical section is null
has product measure zero. -/
theorem measure_prod_null_section
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (B : Set (X × Y)) (hB : MeasurableSet B) :
    (μ.prod ν) (B ∩ {p | ν (Prod.mk p.1 ⁻¹' B) = 0}) = 0 := by
  let Z : Set X := {x | ν (Prod.mk x ⁻¹' B) = 0}
  have hZ : MeasurableSet Z :=
    measurableSet_eq_fun (measurable_measure_prodMk_left hB) measurable_const
  have hmeas : MeasurableSet (B ∩ {p | p.1 ∈ Z}) :=
    hB.inter (hZ.preimage measurable_fst)
  change (μ.prod ν) (B ∩ {p | p.1 ∈ Z}) = 0
  apply Measure.measure_prod_null_of_ae_null hmeas
  apply Filter.Eventually.of_forall
  intro x
  change ν (Prod.mk x ⁻¹' (B ∩ {p | p.1 ∈ Z})) = 0
  by_cases hx : x ∈ Z
  · have hsection : Prod.mk x ⁻¹' (B ∩ {p | p.1 ∈ Z}) = Prod.mk x ⁻¹' B := by
      ext z
      simp [hx]
    rw [hsection]
    exact hx
  · have hsection : Prod.mk x ⁻¹' (B ∩ {p | p.1 ∈ Z}) = ∅ := by
      ext z
      simp [hx]
    rw [hsection, measure_empty]

end ParetoPeeling.HigherDim
