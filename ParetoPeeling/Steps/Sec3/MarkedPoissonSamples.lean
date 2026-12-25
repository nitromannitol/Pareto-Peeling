import ParetoPeeling.Steps.Sec3.IndependentPairSequences
import ParetoPeeling.Proofs.Sec1.Realization

/-! # Marked Poisson samples

Independent sequences of event times and marks can be combined into the
finite-sample construction of a Poisson point process.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace ParetoPeeling

/-- Combining independent iid sequences and applying a measurable mark map
produces an iid sequence with the image product law. -/
theorem prod_infinitePi_map_mark {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (f : α × β → γ) (hf : Measurable f) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν)).map
      (fun p i => f (p.1 i, p.2 i)) = Measure.infinitePi (fun _ : ℕ => (μ.prod ν).map f) := by
  have hpair : Measurable (fun p : (ℕ → α) × (ℕ → β) => fun i => (p.1 i, p.2 i)) :=
    measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hfseq : Measurable (fun y : ℕ → α × β => fun i => f (y i)) :=
    measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  change ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν)).map
    ((fun y : ℕ → α × β => fun i => f (y i)) ∘
      (fun p : (ℕ → α) × (ℕ → β) => fun i => (p.1 i, p.2 i))) = _
  rw [← Measure.map_map hfseq hpair, prod_infinitePi_map_pair]
  exact Measure.infinitePi_map_pi (fun _ : ℕ => μ.prod ν) (fun _ => hf)

/-- Including an independent sample count preserves the product construction. -/
theorem prod_infinitePi_map_mark_with_count {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (f : α × β → γ) (hf : Measurable f) :
    (ρ.prod ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν))).map
      (fun p => (p.1, fun i => f (p.2.1 i, p.2.2 i))) =
    ρ.prod (Measure.infinitePi (fun _ : ℕ => (μ.prod ν).map f)) := by
  have hseq : Measurable (fun p : (ℕ → α) × (ℕ → β) => fun i => f (p.1 i, p.2 i)) :=
    measurable_pi_lambda _ fun i => hf.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  change (ρ.prod ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν))).map
    (Prod.map id (fun p : (ℕ → α) × (ℕ → β) => fun i => f (p.1 i, p.2 i))) = _
  rw [← prod_infinitePi_map_mark μ ν f hf, ← Measure.map_prod_map ρ _ measurable_id hseq]
  congr 1
  exact Measure.map_id

/-- A Poisson number of independent marked samples gives the finite Poisson
point process with the corresponding image intensity. -/
theorem poisson_markedSamples_isPoissonPointProcess {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (r : ℝ≥0) (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν] (f : α × β → Plane) (hf : Measurable f)
    (hna : ∀ x, ((μ.prod ν).map f) {x} = 0) :
    IsPoissonPointProcess
      ((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => μ).prod
        (Measure.infinitePi fun _ : ℕ => ν)))
      (fun p => PoissonConstruction.points (p.1, fun i => f (p.2.1 i, p.2.2 i)))
      ((r : ℝ≥0∞) • ((μ.prod ν).map f)) := by
  let η := (μ.prod ν).map f
  letI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map hf.aemeasurable
  let F : (ℕ × ((ℕ → α) × (ℕ → β))) → PoissonConstruction.Space :=
    fun p => (p.1, fun i => f (p.2.1 i, p.2.2 i))
  have hF : Measurable F := by
    apply measurable_fst.prodMk
    apply measurable_pi_lambda
    intro i
    exact hf.comp (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  have hpres : MeasurePreserving F
      ((poissonMeasure r).prod ((Measure.infinitePi fun _ : ℕ => μ).prod
        (Measure.infinitePi fun _ : ℕ => ν))) (PoissonConstruction.law r η) := by
    refine ⟨hF, ?_⟩
    exact prod_infinitePi_map_mark_with_count (poissonMeasure r) μ ν f hf
  exact (PoissonConstruction.isPoissonPointProcess_points r η hna).comp_measurePreserving hpres

end ParetoPeeling
