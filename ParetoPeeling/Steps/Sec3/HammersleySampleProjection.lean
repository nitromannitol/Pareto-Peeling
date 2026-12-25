import ParetoPeeling.Steps.Sec3.HammersleyChronologicalSinkCount

/-! # Forgetting an independent initial configuration

Projecting a product construction onto its event count, times, and data
preserves their joint sampling law.
-/

open MeasureTheory ProbabilityTheory
namespace ParetoPeeling

/-- An independent intermediate component can be removed from a triple product
without changing the joint law of the remaining components. -/
theorem measurePreserving_prod_forget_middle {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (κ : Measure γ) [IsProbabilityMeasure κ] (η : Measure δ) [IsProbabilityMeasure η] :
    MeasurePreserving (fun p : (((α × β) × γ) × δ) => (p.1.1.1, (p.1.1.2, p.2)))
      (((μ.prod ν).prod κ).prod η) (μ.prod (ν.prod η)) := by
  let f : (((α × β) × γ) × δ) → ((α × β) × δ) := Prod.map Prod.fst id
  have hf : Measurable f := measurable_fst.prodMap measurable_id
  have hmap : ((((μ.prod ν).prod κ).prod η).map f) = (μ.prod ν).prod η := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.map_id]
  have hcomp : (fun p : (((α × β) × γ) × δ) => (p.1.1.1, (p.1.1.2, p.2))) =
      MeasurableEquiv.prodAssoc ∘ f := rfl
  refine ⟨MeasurableEquiv.prodAssoc.measurable.comp hf, ?_⟩
  rw [hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable hf, hmap,
    Measure.prodAssoc_prod]

end ParetoPeeling
